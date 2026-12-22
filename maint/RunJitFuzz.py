#! /usr/bin/env python3

# Compare the JIT and the interpreter and optionally with perltest, using
# randomly generated patterns.
#
# This script generates patterns that concentrate on features whose JIT
# implementation is intricate: recursion, backtracking verbs, atomic groups,
# lookarounds, and captures. Each pattern is run by pcre2test with and without
# JIT, and the outputs (including any mark) are compared. Crashes and timeouts
# are detected as well. Failing patterns are reduced to smaller ones, and are
# written to the standard output as pcre2test input.
#
# It complements the fuzzer in src/pcre2_fuzzsupport.c, which is guided by
# coverage but works on arbitrary bytes. This script has no coverage feedback,
# but most of its patterns are valid, and it needs only a pcre2test binary.
#
# Typical use, from a build directory:
#
#   ../maint/RunJitFuzz.py ./pcre2test
#
# If no pcre2test is given, the one in the current directory is used, or if there
# is none, the one in its parent directory.
#
# Use a build with PCRE2_DEBUG (--enable-debug) so that assertions are checked;
# adding ASan is also useful. Some differences between the JIT and the
# interpreter are already known, so when testing a change it is best to give a
# pcre2test that was built without it as a baseline. Then only new failures are
# reported:
#
#   ../maint/RunJitFuzz.py --baseline=../build-orig/pcre2test ./pcre2test
#
# With --perltest, each reported mismatch is also run by Perl, using the given
# perltest command.
#
#   ../maint/RunJitFuzz.py --perltest=../perltest.sh ./pcre2test
#
# The default is the perltest.sh in the current directory. The command can include
# arguments, for example to select a different Perl. It is split like a shell
# would do, so a path that has spaces needs its own quotes:
#
#   ../maint/RunJitFuzz.py --perltest='../perltest.sh -perl /opt/bin/perl'
#
# Special care is needed if not using the GNU style parameters that use the =
# character to identify the argument, so to avoid problems the following might
# be useful as a workaround:
#
#   maint/RunJitFuzz.py ./pcre2test --perltest
#
# If Perl agrees with either the interpreter or JIT, only the output of the
# other one, which is likely to have the bug, is shown. Otherwise all three are
# shown. This is only a hint, because some differences between PCRE2 and Perl
# are intentional (see the pcre2compat documentation), and Perl might have a bug
# too.
#
# The patterns depend only on the seed and the batch number, not on timing or on
# the number of jobs. Use --batches instead of --time for a repeatable run, or
# --seed and --batch to repeat one batch from an earlier run.
#
# When --perltest is used, patterns with syntax that is not compatible with Perl
# (like non-atomic lookarounds, or \K in a lookaround) are not generated.
#
# Only realistic looking patterns (see find_pointless) are generated, so that
# failures are worth looking at. Use --unreasonable to include the others, for
# example those with (*SKIP:name) without a mark, or something that is never
# reached. They are good for finding crashes, but a mismatch might not be
# important.
#
# Both options change the patterns, so they must be the same to repeat a run. The
# options that were used are shown after the seed, as in "(with: unreasonable)".
#
# The exit status is 0 if there were no failures, 1 if there were some, and 2 if
# the script could not run.

import argparse
from collections import namedtuple
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import itertools
import os
import random
import re
import shlex
import signal
import subprocess
import sys
import tempfile
import time

BATCH_SIZE = 250

# The seconds allowed for running a small number of cases during reduction.
REDUCE_TIMEOUT = 5

# These depend on resource usage, which differs between the JIT and the
# interpreter, so a result that involves one of them cannot be compared: JIT
# stack limit, match limit, recursion loop, depth limit, heap limit.
RESOURCE_ERROR = re.compile(r'^Failed: error -(46|47|52|53|63):', re.MULTILINE)

# JIT does not support everything that the interpreter does.
JIT_UNSUPPORTED = 'JIT compilation was not successful'

# This describes a failure that disappears when its pattern is run alone.
NOT_ISOLATED = 'happens only when the whole batch is run'

VERBS = ('(*:A)', '(*:B)', '(*ACCEPT)', '(*COMMIT)', '(*COMMIT:A)', '(*FAIL)', '(*PRUNE)', '(*PRUNE:A)', '(*SKIP)',
         '(*SKIP:A)', '(*SKIP:B)', '(*THEN)', '(*THEN:B)')
QUITTING_VERBS = ('(*ACCEPT)', '(*COMMIT)', '(*PRUNE)', '(*SKIP)')
ATOMS = ('a', 'b', '.', 'a?', 'b*', 'a+?', '[ab]+', 'a{1,2}')
OPENERS = ('(', '(?:', '(?:', '(?>', '(?|')
LOOKAROUNDS = ('(?=', '(?!', '(?*')
LOOKBEHINDS = (('(?<=', 'a'), ('(?<!', 'b'), ('(?<=', '(*:A)b'), ('(?<*', 'a'))
# The parts of a pattern that matter for finding a \K that is used by a lookaround.
TOKEN = re.compile(r'(?P<bsk>\\K)|\\.|\[[^]]*\]|\(\*[^)]*\)|\(\?&(?P<call>\w+)\)|(?P<lookaround>\(\?<?[=!*])|'
                   r'\(\?<(?P<name>\w+)>|(?P<open>\()|(?P<close>\))')
NON_ATOMIC = re.compile(r'\(\?<?\*')
# The parts of a pattern that matter for finding out if it is reasonable.
PART = re.compile(r'(?P<verb>\(\*(?P<verb_name>[A-Z]*)(?P<arg>:[^)]*)?\))|\(\?&(?P<call>\w+)\)|'
                  r'(?P<open>\((?:\?(?:\(DEFINE\)|<(?P<name>\w+)>|<?[=!*]|[:>|]))?)|(?P<close>\))|(?P<alt>\|)|'
                  r'(?P<quantifier>(?:[?*+]|\{\d*,?\d*\})[?+]?)|(?P<atom>\\.|\[[^]]*\]|.)')
QUANTIFIERS = ('', '', '', '?', '??', '*', '+', '*+', '{0,2}')

# The possible verdicts for a pattern, in increasing order of severity.
SAME, INVALID, SKIPPED, MISMATCH, TIMEOUT, CRASH = range(6)
VERDICT_NAMES = ('same', 'invalid', 'skipped', 'mismatch', 'timeout', 'crash')

# The description of a mismatch, which has the output of each side. The subject is
# None if the difference is in the result of compiling the pattern.
Mismatch = namedtuple('Mismatch', ('subject', 'interpreter', 'jit'))


class ToolError(Exception):
    pass


#######################
# Pattern generation
#######################


# Check that a pattern has no non-atomic lookarounds, and no lookaround that uses
# \K, whether directly or by calling a group.
def is_perl_compatible(pattern):
    if NON_ATOMIC.search(pattern):
        return False
    stack = []  # for each open group, its name (if any) and whether it is a lookaround
    uses = {}  # for each named group, the groups that it calls, and \K
    lookaround_uses = set()
    for token in TOKEN.finditer(pattern):
        kind = token.lastgroup
        if kind in ('bsk', 'call'):
            used = token.group('call') or '\\K'
            for name, is_lookaround in stack:
                if is_lookaround:
                    lookaround_uses.add(used)
                if name:
                    uses.setdefault(name, set()).add(used)
        elif kind in ('lookaround', 'name', 'open'):
            stack.append((token.group('name'), kind == 'lookaround'))
        elif kind == 'close' and stack:
            stack.pop()

    # Follow the calls.
    pending = list(lookaround_uses)
    while pending:
        new = uses.get(pending.pop(), set()) - lookaround_uses
        lookaround_uses |= new
        pending += new
    return '\\K' not in lookaround_uses


# Return where an item ends, including its quantifier if there is one.
def end_with_quantifier(pattern, end):
    after = PART.match(pattern, end)
    return after.end() if after and after.lastgroup == 'quantifier' else end


# Find the first thing in (?(DEFINE)) that is never used, because it is not in a
# group, or that group is not called by the rest of the pattern, either directly or
# by another group. Return its start and end, or None if there is nothing.
def find_unused(pattern):
    definitions = []  # the start, end, and name of each group
    calls = {}  # for each group, the ones that it calls; None is for the rest
    stack = []
    definition = None  # the start and name of the current group in (?(DEFINE))
    for part in PART.finditer(pattern):
        in_define = bool(stack) and stack[-1] == '(?(DEFINE)'
        if part.lastgroup == 'close':
            if stack:
                stack.pop()
            if definition and stack[-1] == '(?(DEFINE)':
                definitions.append((definition[0], end_with_quantifier(pattern, part.end()), definition[1]))
                definition = None
        elif part.group('open'):
            if in_define:
                definition = (part.start(), part.group('name'))
            stack.append(part.group('open'))
        elif in_define:
            return part.span()
        elif part.group('call'):
            calls.setdefault(definition and definition[1], set()).add(part.group('call'))

    used = set()
    pending = [None]
    while pending:
        new = calls.get(pending.pop(), set()) - used
        used |= new
        pending += new
    return next(((start, end) for start, end, name in definitions if name not in used), None)


# Find the first thing in a pattern that is pointless, and so would not have been
# written on purpose. These are:
#
# . A group in (?(DEFINE)) that is never called.
# . (*SKIP:name) when no mark with that name was set before it. Marks set in an
#   atomic group or a lookaround are forgotten when it ends. A called group can
#   also use the marks set before the call, and one call with the mark is enough.
# . (*ACCEPT) or (*FAIL) when followed by something, as it is never reached.
# . (*COMMIT), (*PRUNE), (*SKIP), or (*THEN) when followed by another one of them
#   which always acts first.
# . A quantifier for something that never matches any characters.
# . A lookaround or (?(DEFINE)) with nothing in it.
#
# Return its start and end, and what to replace it with, or None if there is
# nothing. This does not find everything, and patterns that are not valid can give
# any result.
def find_pointless(pattern):
    unused = find_unused(pattern)
    if unused:
        return unused + ('', )

    # For each named group, the marks that it sets, whether it can match any
    # characters, and each (*SKIP:name) that needs a mark from its caller. A group
    # that is not known yet is a recursive call.
    groups = {}
    # For each open group, what to go back to when it ends: its opener, its name,
    # the marks set before it, and whether the outer group can match characters.
    stack = []
    marks = frozenset()
    consumes = False
    ending = None  # where the last verb is, if nothing after it can be reached
    previous = None  # where the last verb is, if it is pointless before another one
    last = (True, marks)  # whether the last item consumes, and the marks set before it
    # A (*SKIP:name) in (?(DEFINE)) might get its mark from a caller, so remember
    # where it is, with its name and replacement, until all the calls were seen.
    missing = {}  # those without a mark in the current group
    all_missing = {}  # those without a mark in their own group
    found = set()  # where those that got their mark from a call are

    for part in PART.finditer(pattern):
        kind = part.lastgroup
        if kind == 'alt':
            ending = previous = None
            continue
        if kind == 'close':
            if not stack:
                continue
            opener, name, old_marks, old_consumes = stack.pop()
            is_empty = pattern.endswith(opener, 0, part.start())
            if name:
                groups[name] = (marks - old_marks, consumes, missing)
            if opener in ('(?=', '(?!', '(?*', '(?<=', '(?<!', '(?<*', '(?(DEFINE)'):
                if is_empty:
                    return part.start() - len(opener), end_with_quantifier(pattern, part.end()), ''
                consumes = False
            if stack and stack[-1][0] == '(?(DEFINE)':
                # This only defines the group. Its marks are set by each call.
                marks = old_marks
                all_missing.update(missing)
                missing = {}
            if opener in ('(?>', '(?=', '(?!', '(?<=', '(?<!', '(?(DEFINE)'):
                marks = old_marks
            last = (consumes, old_marks)
            consumes = consumes or old_consumes
            ending = previous = None
            continue
        if kind == 'quantifier':
            if not last[0]:
                return part.span() + ('', )
            if part.group().endswith('+') and len(part.group()) > 1:
                marks = last[1]
            continue

        if ending:
            return ending + ('', )
        old_marks = marks
        in_definition = bool(stack) and stack[0][0] == '(?(DEFINE)'
        if part.group('verb'):
            verb = part.group('verb_name')
            arg = part.group('arg')
            if verb in ('', 'MARK'):
                marks |= {arg} if arg else set()
            elif verb == 'SKIP' and arg and arg not in marks:
                replacement = '(*SKIP%s)' % min(marks) if marks else ''
                if not in_definition:
                    return part.span() + (replacement, )
                missing[part.span()] = (arg, replacement)
            if verb in ('ACCEPT', 'FAIL', 'F'):
                ending = part.span()
            is_backtracking = verb in ('COMMIT', 'PRUNE', 'SKIP', 'THEN')
            # A verb with a name also sets it, and (*SKIP:name) might be ignored.
            if is_backtracking and previous and not (verb == 'SKIP' and arg):
                return previous + ('', )
            previous = part.span() if is_backtracking and not arg else None
            last = (False, old_marks)
        elif kind == 'open' or part.group('name'):
            stack.append((part.group('open'), part.group('name'), marks, consumes))
            consumes = False
            previous = None
        else:
            new_marks, is_consuming, needed = groups.get(part.group('call'), (frozenset(), True, {}))
            for where, (name, replacement) in needed.items():
                if name in marks:
                    found.add(where)
                elif in_definition:
                    missing[where] = (name, replacement)
            marks |= new_marks
            consumes = consumes or is_consuming
            last = (is_consuming, old_marks)
            previous = None

    for where in sorted(all_missing):
        if where not in found:
            return where + (all_missing[where][1], )
    return None


# Remove everything that is pointless from a pattern. This always ends, because
# each change makes it shorter, or makes a (*SKIP:name) find its mark.
def make_reasonable(pattern):
    found = find_pointless(pattern)
    while found:
        start, end, replacement = found
        pattern = pattern[:start] + replacement + pattern[end:]
        found = find_pointless(pattern)
    return pattern


# This has the conditions that a pattern must meet, if any. It can be changed to
# meet them, but if None is returned it must not be used.
class Rules:

    def __init__(self, for_perl, unreasonable):
        self.for_perl = for_perl
        self.unreasonable = unreasonable

    def apply(self, pattern):
        if not self.unreasonable:
            pattern = make_reasonable(pattern)
        if not pattern or (self.for_perl and not is_perl_compatible(pattern)):
            return None
        return pattern


class Generator:

    def __init__(self, seed, rules):
        self.random = random.Random(seed)
        self.rules = rules

    # Return a lookaround, given its opener and body. If it is non-atomic and the
    # pattern is for Perl, use an atomic one that ends with a verb instead.
    def lookaround(self, opener, body):
        if self.rules.for_perl and NON_ATOMIC.match(opener):
            opener = opener.replace('*', '=')
            body += self.random.choice(('(*FAIL)', '(*SKIP)'))
        return opener + body + ')'

    def item(self, depth, calls):
        choose = self.random.choice
        r = self.random.random()
        if r < 0.25:
            return choose(VERBS)
        if r < 0.4 and calls:
            return choose(calls)
        if r < 0.6 and depth > 0:
            is_lookaround = self.random.random() < 0.3
            opener = choose(LOOKAROUNDS if is_lookaround else OPENERS)
            branches = choose((1, 1, 1, 2, 2, 4))
            body = '|'.join(self.sequence(depth - 1, calls) for _ in range(branches))
            return self.lookaround(opener, body) + choose(QUANTIFIERS)
        if r < 0.73:
            return self.lookaround(*choose(LOOKBEHINDS))
        if r < 0.75:
            return '\\K'
        return choose(ATOMS)

    def sequence(self, depth, calls):
        return ''.join(self.item(depth, calls) for _ in range(self.random.randint(1, 3)))

    # Return the body of a group that is abandoned or accepted by a verb after
    # calling other groups. It has no named verbs of its own, so whatever the
    # called groups leave behind must be handled because of the calls alone.
    def quitting_body(self, calls):
        choose = self.random.choice
        items = [choose(calls)]
        for _ in range(self.random.randint(0, 2)):
            item = choose(calls + ['a', '.', 'a?', '(?:%s|b)' % choose(calls)])
            items.insert(self.random.randint(0, len(items)), item)
        return ''.join(items) + choose(QUITTING_VERBS) + choose(('', 'a', 'b', choose(calls)))

    # Groups call only those defined before them, except that the last one may
    # call itself when it has consumed a character.
    def any_pattern(self):
        groups = ''
        calls = []
        for name in 'xyz':
            if calls and self.random.random() < 0.25:
                body = self.quitting_body(calls)
            else:
                body = self.sequence(1, calls)
            if self.random.random() < 0.3:
                body += '|' + self.sequence(1, calls)
            if name == 'z' and self.random.random() < 0.3:
                body += '|a(?&z)' + self.sequence(0, calls)
            groups += '(?<%s>%s)' % (name, body)
            calls.append('(?&%s)' % name)
        # End some patterns with a verb that looks for the marks set earlier.
        tail = ''
        if self.random.random() < 0.25:
            tail = self.random.choice(('(*SKIP:A)', '(*SKIP:B)')) + self.random.choice('abc')
        return '(?(DEFINE)%s)%s%s' % (groups, self.sequence(2, calls), tail)

    def pattern(self):
        while True:
            pattern = self.rules.apply(self.any_pattern())
            if pattern is not None:
                return pattern

    def subjects(self):
        subjects = {'aaab', 'abaab'}
        for _ in range(3):
            subjects.add(''.join(self.random.choice('aab') for _ in range(self.random.randint(1, 8))))
        return tuple(sorted(subjects))


#######################
# Running pcre2test
#######################
class Tester:

    def __init__(self, path, width, timeout, for_perl):
        self.path = os.path.abspath(path)
        self.width = '-%d' % width
        self.timeout = timeout
        self.modifiers = 'mark'

        try:
            for option in ('jit', 'pcre2-%d' % width):
                result = subprocess.run([self.path, '-C', option], stdout=subprocess.PIPE, universal_newlines=True)
                if result.stdout.strip() != '1':
                    raise ToolError('%s does not support %s' % (path, option))
            # PCRE2 10.37 or earlier don't need allow_lookaround_bsk to use \K in lookarounds
            if not for_perl and 'Unrecognized modifier' not in self.probe('/a/allow_lookaround_bsk\n'):
                self.modifiers += ',allow_lookaround_bsk'
            # Avoid silent fallback to interpreter when JIT is not functional
            if ' 0: a (JIT)' not in self.probe('/a/jitverify\na\n'):
                raise ToolError('%s cannot use JIT on this system' % path)
        except OSError as error:
            raise ToolError('cannot run %s: %s' % (path, error.strerror))

        # Ensure that the output is understood.
        case = ('a(*:A)', ('a', 'b'))
        expected = [' 0: a\nMK: A', 'No match']
        for jit in (False, True):
            if self.run([case], jit) != [(SAME, expected)]:
                raise ToolError('unexpected output from %s%s' % (path, ' with JIT' if jit else ''))

    # Return the output of a small test, to find what is supported.
    def probe(self, text):
        command = [self.path, '-q', self.width]
        return subprocess.run(command, input=text, stdout=subprocess.PIPE, universal_newlines=True).stdout

    # Run a list of (pattern, subjects), returning a (verdict, results) pair for
    # each. The results have one string for each subject; if the pattern does not
    # compile, there is only one, containing the error.
    def run(self, cases, jit):
        text = ''.join('# case %d\n/%s/%s\n%s\n' % (i, pattern, self.modifiers, ''.join('    %s\n' % s
                                                                                        for s in subjects))
                       for i, (pattern, subjects) in enumerate(cases))
        command = [self.path, '-q', self.width, '-subject', 'match_limit=100000']
        if jit:
            command.append('-jitverify')

        verdict = CRASH
        output = ''
        try:
            process = subprocess.run(command,
                                     input=text + '# end\n',
                                     stdout=subprocess.PIPE,
                                     stderr=subprocess.PIPE,
                                     universal_newlines=True,
                                     errors='replace',
                                     timeout=self.timeout)
            output = process.stdout
            detail = 'exit status %d\n%s' % (process.returncode, process.stderr.strip()[-2000:])
            if process.returncode == 0:
                verdict = SAME
        except subprocess.TimeoutExpired as error:
            verdict = TIMEOUT
            output = error.stdout or ''
            if isinstance(output, bytes):
                output = output.decode(errors='replace')
            detail = 'no result after %g seconds' % self.timeout

        # When all is well, there is a complete block for each case.
        blocks = re.split(r'^# (?:case \d+|end)\n', output, flags=re.MULTILINE)[1:]
        done = [(SAME, self.parse(block, case, jit)) for block, case in zip(blocks[:-1], cases)]
        if verdict == SAME:
            if len(done) != len(cases):
                raise ToolError('cannot understand the output of %s' % self.path)
            return done

        # Otherwise, find the guilty cases. The first one without a result is the
        # obvious suspect, so try it alone.
        if len(cases) == 1:
            return [(verdict, [detail])]
        rest = cases[len(done):]
        found = self.run(rest[:1], jit)
        if len(rest) == 1:
            return done + found
        if found[0][0] != SAME:
            return done + found + self.run(rest[1:], jit)

        # The suspect may be innocent, because the last part of the output can be
        # lost. In that case, use bisection.
        middle = len(rest) // 2
        found = self.run(rest[:middle], jit) + self.run(rest[middle:], jit)

        # A failure that depends on the previous patterns, or is intermittent,
        # must not be lost. Attribute it to the first case without a result.
        if all(v == SAME for v, _ in found):
            found[0] = (verdict, [NOT_ISOLATED + '; ' + detail])
        return done + found

    @staticmethod
    def parse(block, case, jit):
        lines = block.rstrip('\n').split('\n')[1:]
        if lines and lines[0].startswith(('Failed:', JIT_UNSUPPORTED)):
            return [lines[0]]
        results = []
        subjects = list(case[1])
        for line in lines:
            if subjects and line == '    ' + subjects[0]:
                subjects.pop(0)
                results.append([])
            elif not results:
                raise ToolError('unexpected pcre2test output for /%s/: %s' % (case[0], line))
            else:
                results[-1].append(re.sub(r' \(JIT\)$', '', line) if jit else line)
        if subjects:
            raise ToolError('missing pcre2test output for /%s/' % case[0])
        return ['\n'.join(result) for result in results]

    # Compare JIT with the interpreter for each case, returning a verdict and
    # a description for each, which is a Mismatch or a string.
    def compare(self, cases):
        return [
            self.judge(case, *results) for case, *results in zip(cases, self.run(cases, False), self.run(cases, True))
        ]

    @staticmethod
    def judge(case, interpreter, jit):
        for name, (verdict, results) in (('JIT', jit), ('interpreter', interpreter)):
            if verdict != SAME:
                return verdict, '%s %s: %s' % (name, VERDICT_NAMES[verdict], results[0])
        if jit[1][0].startswith(JIT_UNSUPPORTED):
            return SKIPPED, jit[1][0]
        if len(interpreter[1]) != len(case[1]) or len(jit[1]) != len(case[1]):
            if interpreter[1] == jit[1]:
                return INVALID, interpreter[1][0]
            return MISMATCH, Mismatch(None, interpreter[1][0], jit[1][0])

        verdict = SAME
        for subject, expected, actual in zip(case[1], interpreter[1], jit[1]):
            if RESOURCE_ERROR.search(expected) or RESOURCE_ERROR.search(actual):
                verdict = SKIPPED
            elif expected != actual:
                return MISMATCH, Mismatch(subject, expected, actual)
        return verdict, ''


#######################
# Running Perl
#######################
class PerlTester:

    def __init__(self, command):
        self.command = command
        try:
            path, *self.arguments = shlex.split(command)
        except ValueError:
            raise ToolError('invalid perltest command: %s' % command)
        self.path = os.path.abspath(path)
        if not os.path.isfile(self.path):
            raise ToolError('cannot find %s' % path)
        for subject, expected in (('a', ' 0: a\nMK: A'), ('b', 'No match')):
            result = self.run('a(*:A)', subject)
            if result != expected:
                raise ToolError('unexpected output from %s: %s' % (command, result))

    # Run one pattern with one subject, returning the output in the same format as
    # that of pcre2test, or a description of the error.
    def run(self, pattern, subject):
        # The standard input of Perl is its script, so the test must be in a file.
        with tempfile.TemporaryDirectory() as directory:
            path = os.path.join(directory, 'testinput')
            with open(path, 'w') as file:
                file.write('/%s/mark\n    %s\n\n' % (pattern, subject))
            try:
                process = subprocess.Popen(['sh', self.path, *self.arguments, path],
                                           stdin=subprocess.DEVNULL,
                                           stdout=subprocess.PIPE,
                                           stderr=subprocess.PIPE,
                                           universal_newlines=True,
                                           errors='replace',
                                           start_new_session=True)
            except OSError as error:
                raise ToolError('cannot run %s: %s' % (self.path, error.strerror))
            with process:
                try:
                    output, errors = process.communicate(timeout=REDUCE_TIMEOUT)
                except subprocess.TimeoutExpired:
                    os.killpg(process.pid, signal.SIGKILL)
                    return 'no result after %g seconds' % REDUCE_TIMEOUT
        if process.returncode != 0:
            return ('exit status %d\n%s' % (process.returncode, errors.strip()[-2000:])).rstrip()

        # Remove the version, and the copy of the input. The subject is missing if
        # the pattern does not compile.
        version, _, output = output.partition('\n')
        if not version.startswith('Perl '):
            raise ToolError('no Perl version in the output of: %s' % self.command)
        for line in ('/%s/mark\n' % pattern, '    %s\n' % subject):
            if output.startswith(line):
                output = output[len(line):]
        return output.rstrip('\n')


# Return the text for a failure. When there is a PerlTester, use it to find which
# side of a mismatch is likely to be wrong, and leave out the other one.
def describe(perl, case, text):
    if not isinstance(text, Mismatch):
        return text
    lines = ['subject: ' + text.subject] if text.subject is not None and len(case[1]) > 1 else []
    outputs = [('interpreter', text.interpreter), ('JIT', text.jit)]
    if perl is not None and text.subject is not None:
        expected = perl.run(case[0], text.subject)
        if expected == text.interpreter:
            outputs = [('JIT (interpreter agrees with Perl)', text.jit)]
        elif expected == text.jit:
            outputs = [('interpreter (JIT agrees with Perl)', text.interpreter)]
        else:
            outputs.append(('Perl', expected))
    for name, output in outputs:
        lines += [name + ':', output]
    return '\n'.join(lines)


# Return the verdict and description for each case, with a flag that is set if it
# is a failure that is worse than that of the baseline (if there is one).
def find_failures(tester, baseline, cases):
    found = [(verdict, text, verdict >= MISMATCH) for verdict, text in tester.compare(cases)]
    failed = [i for i, (_, _, is_failure) in enumerate(found) if is_failure]
    if baseline is not None and failed:
        if any(found[i][0] != MISMATCH and NOT_ISOLATED in found[i][1] for i in failed):
            old = baseline.compare(cases)
        else:
            old = dict(zip(failed, baseline.compare([cases[i] for i in failed])))
        for i in failed:
            verdict, text, _ = found[i]
            old_verdict = old[i][0]
            found[i] = (verdict, text, verdict > old_verdict or old_verdict < MISMATCH)
    return found


#######################
# Reduction
#######################


# Remove parts of a failing case for as long as it fails in the same way. The
# result might fail for a different reason, but it is still a failure. Removing a
# part can create something that would not have been generated, which must be
# avoided.
def reduce_case(tester, baseline, rules, case, verdict, text, deadline):
    # Finding a crash or a timeout in a batch is slow, so try those one by one.
    part_size = 50 if verdict == MISMATCH else 1

    def first_failure(candidates):
        for start in range(0, len(candidates), part_size):
            part = candidates[start:start + part_size]
            for candidate, (new_verdict, new_text, is_failure) in zip(part, find_failures(tester, baseline, part)):
                if is_failure and new_verdict == verdict:
                    return candidate, new_text
            if time.monotonic() > deadline:
                break
        return None

    pattern, subjects = case
    smaller = first_failure([(pattern, (subject, )) for subject in subjects])
    if smaller is None:
        return case, text
    case, text = smaller

    size = len(pattern) // 2
    while size > 0 and time.monotonic() < deadline:
        pattern, subjects = case
        step = max(1, size // 4)
        shorter = [rules.apply(pattern[:i] + pattern[i + size:]) for i in range(0, len(pattern) - size + 1, step)]
        candidates = [(p, subjects) for p in shorter if p and len(p) < len(pattern)]
        if len(subjects[0]) > size:
            candidates += [(pattern, (subjects[0][:i] + subjects[0][i + size:], ))
                           for i in range(len(subjects[0]) - size + 1)]
        # A trailing backslash would not be delimited.
        candidates = [c for c in candidates if not c[0].endswith('\\')]
        smaller = first_failure(candidates)
        if smaller is not None:
            case, text = smaller
            size = min(size, len(case[0]) // 2)
        elif size > 8:
            size //= 2
        else:
            size -= 1
    return case, text


#######################
# Main program
#######################
def find_pcre2test():
    name = 'pcre2test.exe' if os.name == 'nt' else 'pcre2test'
    for directory in (os.curdir, os.pardir):
        path = os.path.join(directory, name)
        if os.path.isfile(path) and os.access(path, os.X_OK):
            print('Using %s' % path, file=sys.stderr)
            return path
    raise ToolError('cannot find %s in the current directory or its parent' % name)


def run_batch(tester, baseline, rules, seed, number):
    generator = Generator('%d:%d' % (seed, number), rules)
    cases = [(generator.pattern(), generator.subjects()) for _ in range(BATCH_SIZE)]
    return number, cases, find_failures(tester, baseline, cases)


def print_failure(case, verdict, text, batches, modifiers):
    print('# %s, from batch %s' % (VERDICT_NAMES[verdict], ', '.join(map(str, sorted(batches)))))
    for line in text.split('\n'):
        print('#   ' + line)
    print('/%s/%s\n%s' % (case[0], modifiers, ''.join('    %s\n' % s for s in case[1])), flush=True)


def fuzz(args):
    for_perl = args.perltest is not None
    tester = Tester(args.pcre2test or find_pcre2test(), args.width, args.timeout, for_perl)
    baseline = Tester(args.baseline, args.width, args.timeout, for_perl) if args.baseline else None
    perl = PerlTester(args.perltest) if for_perl else None
    rules = Rules(for_perl, args.unreasonable)

    counts = [0] * len(VERDICT_NAMES)
    known = 0
    failures = []
    deadline = time.monotonic() + args.time
    if args.batch is not None:
        numbers = iter([args.batch])
    elif args.batches is not None:
        numbers = iter(range(args.batches))
    else:
        numbers = itertools.count()
    is_timed = args.batch is None and args.batches is None

    flavors = [name for name, is_set in (('Perl', for_perl), ('unreasonable', args.unreasonable)) if is_set]
    flavor = ' (with: %s)' % ', '.join(flavors) if flavors else ''
    print('Seed %d%s, %d jobs' % (args.seed, flavor, args.jobs), file=sys.stderr)
    with ThreadPoolExecutor(args.jobs) as executor:
        pending = set()
        while True:
            while len(pending) < args.jobs and (not is_timed or time.monotonic() < deadline):
                number = next(numbers, None)
                if number is None:
                    break
                pending.add(executor.submit(run_batch, tester, baseline, rules, args.seed, number))
            if not pending:
                break
            finished, pending = wait(pending, return_when=FIRST_COMPLETED)
            for future in finished:
                number, cases, results = future.result()
                for case, (verdict, text, is_failure) in zip(cases, results):
                    counts[verdict] += 1
                    if is_failure:
                        failures.append((case, verdict, text, number))
                    elif verdict >= MISMATCH:
                        known += 1

        # Put the worst failures first, and then the shortest.
        failures.sort(key=lambda f: (-f[1], len(f[0][0]), f[0]))
        chosen = failures[:args.reduce]
        for t in filter(None, (tester, baseline)):
            t.timeout = min(t.timeout, REDUCE_TIMEOUT)
        if chosen:
            print('Reducing %d of %d failures' % (len(chosen), len(failures)), file=sys.stderr)
        deadline = time.monotonic() + args.reduce_time
        reduced = executor.map(lambda f: reduce_case(tester, baseline, rules, *f[:3], deadline), chosen)
        groups = {}
        for (case, text), (_, verdict, _, number) in zip(reduced, chosen):
            groups.setdefault((case, verdict), (text, []))[1].append(number)

        # Describe them in parallel, because running Perl can be slow.
        reports = [(case, verdict, text, batches) for (case, verdict), (text, batches) in groups.items()]
        reduced_count = len(reports)
        reports += [(case, verdict, text, [number]) for case, verdict, text, number in failures[args.reduce:]]
        descriptions = executor.map(lambda r: describe(perl, r[0], r[2]), reports)
        for i, ((case, verdict, _, batches), text) in enumerate(zip(reports, descriptions)):
            if i == reduced_count:
                print('# The following failures have not been reduced.\n')
            print_failure(case, verdict, text, batches, tester.modifiers)

    print('%d patterns: %s' % (sum(counts), ', '.join('%d %s' % (n, name) for n, name in zip(counts, VERDICT_NAMES))),
          file=sys.stderr)
    if baseline is not None:
        print('%d failures were ignored because the baseline also fails' % known, file=sys.stderr)
    print('%d failures reported' % len(failures), file=sys.stderr)
    return 1 if failures else 0


def positive(text):
    value = int(text)
    if value <= 0:
        raise argparse.ArgumentTypeError('must be greater than zero')
    return value


def main():
    parser = argparse.ArgumentParser(description='Compare JIT with the interpreter, using random patterns.')
    parser.add_argument('pcre2test',
                        nargs='?',
                        help='the pcre2test program to be tested (default: the first one found by looking at '
                        'the current directory and its parent)')
    parser.add_argument('--baseline', metavar='PCRE2TEST', help='ignore failures that this pcre2test also has')
    parser.add_argument('--perltest',
                        nargs='?',
                        const='perltest.sh',
                        metavar='COMMAND',
                        help='use this perltest.sh, which can be followed by arguments like -perl (default: the '
                        'one in the current directory) to find which side of the mismatch disagrees with Perl')
    parser.add_argument('--unreasonable',
                        action='store_true',
                        help='also use patterns that nobody would write on purpose, such as (*SKIP:name) without '
                        'a mark, or something that is never reached')
    parser.add_argument('--width', type=int, choices=(8, 16, 32), default=8, help='code unit width (default 8)')
    parser.add_argument('--seed', type=int, default=None, help='random seed (default: chosen at random and shown)')
    parser.add_argument('--time', type=positive, default=45, help='seconds to spend on new patterns (default 45)')
    parser.add_argument('--batches',
                        type=positive,
                        help='run this number of batches of %d patterns, instead of using --time' % BATCH_SIZE)
    parser.add_argument('--batch', type=int, metavar='NUMBER', help='run only this batch, to repeat a failure')
    parser.add_argument('--jobs',
                        type=positive,
                        default=max(1, (os.cpu_count() or 1) // 2),
                        help='number of parallel jobs (default: half the number of processors)')
    parser.add_argument('--timeout', type=positive, default=10, help='seconds allowed for each batch (default 10)')
    parser.add_argument('--reduce', type=positive, default=20, help='maximum number of failures to reduce (default 20)')
    parser.add_argument('--reduce-time',
                        type=positive,
                        default=60,
                        help='maximum seconds to spend on reducing failures (default 60)')
    args = parser.parse_args()

    if args.seed is None:
        args.seed = random.randrange(1 << 32)

    try:
        return fuzz(args)
    except ToolError as error:
        print('** %s' % error, file=sys.stderr)
        return 2


if __name__ == '__main__':
    sys.exit(main())
