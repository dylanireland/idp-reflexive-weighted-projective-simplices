#!/usr/bin/env python3
"""Checks the examples of the paper "A conjectured classification of IDP reflexive weighted projective
space simplices is false" from the definitions.

Run it with:  python3 verify.py        (Python 3.8 or later, no other packages, less than a minute)

THE OBJECTS.  A list q of positive whole numbers, for example (3, 6, 20, 30), defines a solid body P:
the smallest convex body that contains the points (1,0,0,0), (0,1,0,0), (0,0,1,0), (0,0,0,1) and
(-3,-6,-20,-30). Points with whole number coordinates are called lattice points.

P is IDP if for k = 2, 3, 4, ... every lattice point of the k times larger body kP is a sum of k lattice
points of P. P is reflexive if its facets are the solutions of equations u_1 z_1 + ... + u_n z_n = 1 with
whole numbers u_i.

THE CLAIM UNDER TEST.  Let r_1 < ... < r_d be the different numbers in q, and let x_i say how often r_i
occurs. Braun, Davis, Hanely, Lane and Solus conjectured: if the numbers x_1, ..., x_d are given, and for
all i < j it is given whether r_i divides r_j (and this happens at least once), then there is exactly one q
for which P is IDP and reflexive.

This program finds two such q in one case and none in two other cases. It uses no theorem about these
bodies. The last line is CONFIRMED if all is well; otherwise the program stops with an error."""

import json
import os
import sys
import time
from fractions import Fraction
from itertools import product

HERE = os.path.dirname(os.path.abspath(__file__))
START = time.time()


def check(condition, message):
    if not condition:
        sys.exit("ERROR: " + message)


def say(text):
    print("%5.1f s  %s" % (time.time() - START, text), flush=True)


# ---------------------------------------------------------------- the body P of a list q

class Body:
    """P = conv(-q, e_1, ..., e_n). Every point y = (k, z) of R^(n+1) is a combination
    c_0 (1, -q) + c_1 (1, e_1) + ... + c_n (1, e_n) in exactly one way, and z lies in kP if and only if
    all c_j are >= 0. The function "coefficients" gives the numbers D c_j, where D > 0 is the absolute
    value of the determinant of the n + 1 vectors. They are found by solving linear equations."""

    def __init__(self, q):
        self.q = tuple(q)
        self.n = n = len(q)
        self.vertices = [tuple(-c for c in q)] + [tuple(int(i == j) for i in range(n)) for j in range(n)]
        size = n + 1
        rows = [[Fraction(1)] * size] + [[Fraction(v[i]) for v in self.vertices] for i in range(n)]
        rows = [row + [Fraction(int(i == j)) for j in range(size)] for i, row in enumerate(rows)]
        det = Fraction(1)
        for i in range(size):                              # Gauss-Jordan elimination
            p = next(k for k in range(i, size) if rows[k][i] != 0)
            if p != i:
                rows[i], rows[p] = rows[p], rows[i]
                det = -det
            det *= rows[i][i]
            lead = rows[i][i]
            rows[i] = [v / lead for v in rows[i]]
            for k in range(size):
                if k != i and rows[k][i] != 0:
                    f = rows[k][i]
                    rows[k] = [a - f * b for a, b in zip(rows[k], rows[i])]
        self.D = abs(int(det))
        inverse = [row[size:] for row in rows]
        self.functions = [[int(v * self.D) for v in row] for row in inverse]
        check(all(Fraction(a, self.D) == b for f, row in zip(self.functions, inverse) for a, b in zip(f, row)),
              "the coefficients do not have the denominator D")

    def coefficients(self, k, z):
        return tuple(f[0] * k + sum(a * b for a, b in zip(f[1:], z)) for f in self.functions)

    def is_reflexive(self):
        # The facet opposite to vertex j is c_j = 0. It must have the form <u, z> = 1 with whole numbers u.
        for f in self.functions:
            check(f[0] > 0, "the origin is not inside")
            if any(a % f[0] for a in f[1:]):
                return False
        return True

    def lattice_points(self, k):
        """All lattice points of kP, by a scan: n - 1 coordinates run through a box, the facets bound the last one."""
        n, out = self.n, []
        low = [min(k * v[i] for v in self.vertices) for i in range(n)]
        for head in product(*[range(low[i], k + 1) for i in range(n - 1)]):
            a, b = low[-1], k
            for f in self.functions:
                rest = f[0] * k + sum(u * v for u, v in zip(f[1:n], head))       # rest + f[n] * last >= 0
                if f[n] > 0:
                    a = max(a, -(rest // f[n]))
                elif f[n] < 0:
                    b = min(b, rest // -f[n])
                elif rest < 0:
                    b = a - 1
                if a > b:
                    break
            out.extend(head + (last,) for last in range(a, b + 1))
        return out

    def idp_by_scan(self):
        """For k > n a point of kP has a coefficient >= 1, so a vertex can be taken away. So k = 2, ..., n is enough."""
        one = self.lattice_points(1)
        before, counts = set(one), [len(one)]
        for k in range(2, self.n + 1):
            now = self.lattice_points(k)
            counts.append(len(now))
            sums = {tuple(map(sum, zip(a, b))) for a in before for b in one}
            if not all(p in sums for p in now):
                return False, counts
            before = set(now)
        return True, counts

    def classes(self):
        """The lattice points whose coefficients are all < 1, each given by the numbers D c_j. Modulo the vertices
        every lattice point is equal to exactly one of them. They are generated here from the unit vectors."""
        D = self.D
        steps = [tuple(f[i] % D for f in self.functions) for i in range(self.n + 1)]
        zero = (0,) * (self.n + 1)
        seen, todo = {zero}, [zero]
        while todo:
            c = todo.pop()
            for s in steps:
                e = tuple((a + b) % D for a, b in zip(c, s))
                if e not in seen:
                    seen.add(e)
                    todo.append(e)
        check(len(seen) == D, "the number of classes is not D")
        return seen

    def undecomposable(self, first=True):
        """Every lattice point of the cone is a class plus vertices. So P is IDP if and only if every class of
        height >= 2 is a sum of classes of height 1 without any carry, and for this it is enough that one of
        them can be taken away. Returns the classes for which this is not possible (only one if first is set)."""
        D, keep, bad = self.D, [], []
        for j, v in enumerate(self.vertices):              # equal entries of q give equal coefficients: look at one of them
            if j == 0 or self.q.index(self.q[j - 1]) == j - 1:
                keep.append(j)
        one, more = [], []
        for c in sorted(self.classes()):
            total = sum(c)
            check(total % D == 0, "a height is not a whole number")
            short = tuple(c[j] for j in keep)
            if total == D:
                one.append(short)
            elif total > D:
                more.append((total // D, c, short))
        good = one[:1]
        for height, c, short in more:
            for s in good:
                if all(map(int.__le__, s, short)):
                    break
            else:
                for s in one:
                    if all(map(int.__le__, s, short)):
                        good.append(s)
                        break
                else:
                    bad.append((height, c))
                    if first:
                        break
        return bad

    def is_idp(self):
        return not self.undecomposable()


def pattern(r):
    """The divisibility relations: all pairs i < j such that r_i divides r_j."""
    return tuple((i + 1, j + 1) for i in range(len(r)) for j in range(i + 1, len(r)) if r[j] % r[i] == 0)


def expand(r, x):
    return tuple(c for c, m in zip(r, x) for _ in range(m))


# ---------------------------------------------------------------- all reflexive bodies with given numbers x_i

def divisors(m):
    small = [a for a in range(1, int(m ** 0.5) + 2) if a * a <= m and m % a == 0]
    return sorted(set(small + [m // a for a in small]))


def reflexive_supports(x, wanted=None):
    """All r_1 < ... < r_d such that every r_i divides N = 1 + sum x_i r_i. (The bodies for which the test
    is_reflexive() succeeds are exactly these; main() compares the two on examples.) With S_i = N / r_i this is
        x_1/S_1 + ... + x_d/S_d + 1/N = 1,   S_1 > ... > S_d >= 2,   S_i divides N,
    and it has finitely many solutions. If "wanted" is a pattern, only r with this pattern are listed."""
    d, found, S = len(x), [], [0] * len(x)

    def fits(i):
        return wanted is None or all((S[i] % S[j] == 0) == ((i + 1, j + 1) in wanted) for j in range(i + 1, d))

    def go(i, rest):                                       # rest = what S_1, ..., S_(i+1) and N have to add up to
        P, Q = rest.numerator, rest.denominator
        if i == 0:                                         # x/S + 1/N = P/Q. With g = PS - xQ: N = QS/g, S | N iff g | Q
            for g in divisors(Q):
                if (x[0] * Q + g) % P == 0:
                    S[0] = (x[0] * Q + g) // P
                    N = Q // g * S[0]
                    if (d == 1 or S[0] > S[1]) and all(N % s == 0 for s in S) and fits(0):
                        r = tuple(N // s for s in S)
                        check(1 + sum(a * b for a, b in zip(x, r)) == N, "the sum is wrong")
                        found.append(r)
            return
        low = x[i] * Q // P + 1                            # x_i/S_i < rest <= (x_1 + ... + x_i + 1)/S_i
        if i < d - 1:
            low = max(low, S[i + 1] + 1)
        for s in range(low, (sum(x[:i + 1]) + 1) * Q // P + 1):
            S[i] = s
            if fits(i):
                go(i - 1, rest - Fraction(x[i], s))

    go(d - 1, Fraction(1))
    return sorted(found)


def posets(d):
    """All sets of pairs i < j that are transitive."""
    pairs = [(i, j) for i in range(1, d + 1) for j in range(i + 1, d + 1)]
    out = []
    for bits in product((0, 1), repeat=len(pairs)):
        rel = {p for p, b in zip(pairs, bits) if b}
        if all((a, d2) in rel for a, b in rel for c, d2 in rel if b == c):
            out.append(tuple(p for p in pairs if p in rel))
    return out


# ---------------------------------------------------------------- the checks

def part_1(data):
    print("PART 1. Two bodies with the same numbers x_i and the same divisibility relations")
    seen = set()
    for item in data["two_simplices"]:
        q = item["q"]
        P = Body(q)
        ok, counts = P.idp_by_scan()
        check(P.is_reflexive() and P.D == 1 + sum(q) == item["N"], "not reflexive: %r" % q)
        check(ok and P.is_idp(), "not IDP: %r" % q)
        seen.add(pattern(q))
        say("q = %s: reflexive, IDP, volume %d, lattice points of P, 2P, 3P, 4P: %s, divisibility %s"
            % (tuple(q), P.D, counts, pattern(q)))
    check(seen == {((1, 2), (1, 4), (2, 4))}, "the relations differ")
    # the test can fail: these are known not to be IDP
    for q in ((1, 3, 10, 15), (2, 9, 12, 12)):
        P = Body(q)
        check(P.is_reflexive() and not P.idp_by_scan()[0] and not P.is_idp(), "wrong answer for %r" % (q,))
    say("both ways to test IDP reject (1,3,10,15) and (2,9,12,12), as they should")
    for a, b in data["pairs_with_more_entries"]:
        A, B = Body(a), Body(b)
        ra, rb = sorted(set(a)), sorted(set(b))
        check(A.is_reflexive() and B.is_reflexive() and A.is_idp() and B.is_idp(), "wrong pair %r %r" % (a, b))
        check(ra != rb and pattern(ra) == pattern(rb), "the pair has different relations")
        check([a.count(c) for c in ra] == [b.count(c) for c in rb], "the pair has different multiplicities")
        say("%s and %s: both reflexive and IDP, same x = %s, same relations" % (tuple(a), tuple(b), [a.count(c) for c in ra]))


def part_2(data):
    print("PART 2. x = (1,1,1,1,2): two sets of relations without any such body")
    x = (1, 1, 1, 1, 2)
    for name, item in sorted(data["posets_without_simplex"].items()):
        wanted = tuple(tuple(p) for p in item["relations"])
        check(pattern(item["example_r"]) == wanted, "the example does not have these relations")
        supports = reflexive_supports(x, wanted)
        for r in supports:
            q = expand(r, x)
            P = Body(q)
            check(P.is_reflexive() and pattern(r) == wanted, "wrong entry in the list")
            check(not P.is_idp(), "an IDP body with these relations: %r" % (q,))
        listed = [tuple(e["r"]) for e in item["necessary_condition"]]
        check(all(r in supports for r in listed), "one of the bodies of the paper is missing")
        say("relations %s: %d reflexive bodies, none is IDP" % (name, len(supports)))
        for e in item["necessary_condition"]:              # the point that the paper names: its coefficient at -q is b/N
            P = Body(expand(e["r"], x))
            bad = P.undecomposable(first=False)
            check((2, e["b"]) in [(h, c[0]) for h, c in bad], "the point of the paper can be written as a sum")
            say("  r = %s: the point with b = %d is no sum of two lattice points" % (tuple(e["r"]), e["b"]))


def part_3(data):
    print("PART 3. Few different numbers")
    for x in [(a,) for a in range(1, 4)] + [(a, b) for a in range(1, 4) for b in range(1, 4)]:
        have = [r for r in reflexive_supports(x) if Body(expand(r, x)).is_idp()]
        if len(x) == 1:
            want = [(1,)]
        else:
            want = [(1, 1 + x[0]), (1 + x[1], 1 + (1 + x[1]) * x[0])]
        check(sorted(have) == sorted(want), "d = %d, x = %r" % (len(x), x))
    say("d = 1 and d = 2, all x_i <= 3: exactly the bodies of the source, one for each set of relations")
    for x in product((1, 2), repeat=3):
        have = [r for r in reflexive_supports(x) if Body(expand(r, x)).is_idp()]
        check(sorted(pattern(r) for r in have) == sorted(posets(3)), "d = 3, x = %r" % (x,))
    say("d = 3, all x_i <= 2: exactly one body for each of the 7 sets of relations")
    x = (1, 1, 1, 1)
    supports = reflexive_supports(x)
    for q in product(range(1, 13), repeat=4):              # the list against the definition, for small numbers
        if q[0] < q[1] < q[2] < q[3]:
            check(Body(q).is_reflexive() == (q in supports), "the list of reflexive bodies is wrong at %r" % (q,))
    table = {}
    for r in supports:
        if Body(r).is_idp():
            table.setdefault(pattern(r), []).append(r)
    check(set(table) == set(posets(4)), "some relations have no body")
    several = {p: sorted(v) for p, v in table.items() if len(v) > 1}
    want = {tuple(tuple(p) for p in e["relations"]): sorted(tuple(r) for r in e["r"]) for e in data["several_for_1111"]}
    check(several == want, "the table for x = (1,1,1,1) is wrong")
    say("d = 4, x = (1,1,1,1): %d reflexive bodies, %d are IDP; of the %d sets of relations %d have one body, %d have several:"
        % (len(supports), sum(map(len, table.values())), len(posets(4)), len(table) - len(several), len(several)))
    for p, v in sorted(several.items()):
        print("         %s: %s" % (p, v))


if __name__ == "__main__":
    with open(os.path.join(HERE, "examples.json")) as f:
        DATA = json.load(f)
    part_1(DATA)
    part_2(DATA)
    part_3(DATA)
    say("finished")
    print("CONFIRMED")
