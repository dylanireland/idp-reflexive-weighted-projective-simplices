#!/usr/bin/env python3
"""Second check of the paper "A conjectured classification of IDP reflexive weighted projective space
simplices is false". It shares no code with verify.py and follows the proofs, which use only remainders.

Run it with:  python3 second_check.py        (Python 3.8 or later, no other packages, less than a minute)

NOTATION.  q has the different entries r_1 < ... < r_d, and r_i occurs x_i times. N = 1 + sum x_i r_i, and
S_i = N / r_i is a whole number for every i. For b = 0, 1, ..., N - 1 let

    w(b) = b - sum x_i * (b // S_i),

and let c be "below" b if c <= b and c % S_i <= b % S_i for all i. Lemma 2.1 of the paper: the simplex of q is
IDP if and only if every b with w(b) >= 2 has a c below it with w(c) = 1. The program checks

 1. Table 1, which shows that (3,6,20,30) and (3,12,32,48) are IDP,
 2. the steps of Section 4 and the four points that no other point is below, and the step "exactly two",
 3. Proposition 2.2 (a new greatest element) on examples,
 4. Table 3 with another way to list all reflexive simplices with four different entries,
 5. the formulas of the source for three different entries.

The last line is CONFIRMED if all is well; otherwise the program stops with an error."""

import itertools
import json
import os
import sys

with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "examples.json")) as f:
    DATA = json.load(f)


def need(ok, *what):
    if not ok:
        print("ERROR:", *what)
        sys.exit(1)


class Weights:
    """The numbers N, S_i and x_i of a reflexive simplex."""

    def __init__(self, r, x):
        self.r, self.x = tuple(r), tuple(x)
        self.N = 1 + sum(a * b for a, b in zip(r, x))
        need(all(self.N % a == 0 for a in r), "not reflexive", r, x)
        self.S = tuple(self.N // a for a in r)

    def w(self, b):
        h = b
        for s, m in zip(self.S, self.x):
            h -= m * (b // s)
        return h

    def rest(self, b):
        return tuple(b % s for s in self.S)

    def below(self, c, b):
        if c > b:
            return False
        for s in self.S:
            if c % s > b % s:
                return False
        return True

    def idp(self):
        ones = []                                      # the remainders of all c < b with w(c) = 1
        for b in range(1, self.N):
            rb = self.rest(b)
            if self.w(b) == 1:
                ones.append(rb)
            elif 0 in rb and not any(all(u <= v for u, v in zip(rc, rb)) for rc in ones):
                return False                           # if no remainder of b is 0, then 1 is below b
        return True

    def order(self):
        d = len(self.r)
        return {(i + 1, j + 1) for i in range(d) for j in range(d) if i != j and self.r[j] % self.r[i] == 0}


def relations(pairs):
    return {tuple(p) for p in pairs}


# 1. ------------------------------------------------------------------------------------------ Table 1
def table_1():
    for item in DATA["two_simplices"]:
        W = Weights(item["q"], (1, 1, 1, 1))
        need(W.N == item["N"] and list(W.S) == item["S"], "N or S", item["q"])
        need(W.order() == {(1, 2), (1, 4), (2, 4)}, "relations", item["q"])
        half = item["half"]["c"]
        served = {}
        need(2 * half == W.N and W.w(half) == 1 and W.w(1) == 1, "the points 1 and N/2")
        for lo, hi in item["half"]["serves"]:
            for b in range(lo, hi + 1):
                served[b] = half
        for b in range(1, W.N):
            if b % 2 and b % 3:
                served[b] = 1
        for b in item["height_one"]:
            need(b not in served and W.w(b) == 1, "height one", b)
            served[b] = b
        for row in item["table"]:
            need(W.w(row["c"]) == 1 and list(W.rest(row["c"])) == row["residues"], "row", row)
            for b in row["serves"]:
                need(b not in served, "b occurs twice", b)
                served[b] = row["c"]
        need(sorted(served) == list(range(1, W.N)), "some b is missing", item["q"])
        need(all(W.below(c, b) for b, c in served.items()), "a c is not below its b", item["q"])
        need(W.idp(), "IDP", item["q"])
        print("Table 1, q = %s: S = %s, all b from 1 to %d are served by c = %s or have height 1"
              % (tuple(item["q"]), W.S, W.N - 1, sorted({1, half} | {row["c"] for row in item["table"]})))


# 2. ------------------------------------------------------------------- solutions of the necessary condition
def frac_less(a, b, c, d):
    return a * d < c * b


def steps(x, order):
    """All (S_1..S_d, N) with sum x_i/S_i + 1/N = 1, S_i | N, the given order and
    S_j - sum_{i>j} x_i (S_j // S_i) = 1 + x_j for all j. Plain scans, S_d first. Also returns the sets of each step."""
    d = len(x)
    partial, sets = [((), 1, 1)], []                   # (S_(j+1), ..., S_d), and what is left as a fraction p/q
    for j in range(d - 1, -1, -1):
        new = []
        for S, p, q in partial:
            top = (sum(x[:j + 1]) + 1) * q // p        # x_j/S_j < p/q <= (x_1 + ... + x_j + 1)/S_j
            for s in range(S[0] + 1 if S else 2, top + 1):
                if not frac_less(x[j], s, p, q):
                    continue
                if s - sum(m * (s // t) for m, t in zip(x[j + 1:], S)) != 1 + x[j]:
                    continue
                if any((s % t == 0) != ((j + 1, j + 2 + k) in order) for k, t in enumerate(S)):
                    continue
                new.append(((s,) + S, p * s - x[j] * q, q * s))
        partial = new
        sets.append(sorted({S[0] for S, _, _ in partial}))
    out = []
    for S, p, q in partial:
        if q % p == 0 and all((q // p) % s == 0 for s in S):
            out.append((S, q // p))
    return out, sets


def section_4():
    x = (1, 1, 1, 1, 2)
    paper = {"A": [[3], [4], [13], [195, 234, 273]], "B": [[3], [4], [13], [208]]}
    for name in "AB":
        item = DATA["posets_without_simplex"][name]
        order = relations(item["relations"])
        found, sets = steps(x, order)
        need(sets[:4] == paper[name], "steps", name, sets[:4])
        want = {(tuple(e["S"]), e["N"]) for e in item["necessary_condition"]}
        need(set(found) == want and len(found) == 2, "the list of the paper", name, found)
        print("poset %s: S_5, S_4, S_3, S_2 in %s, then %s" % (name, sets[:4], sorted(found)))
        for e in item["necessary_condition"]:
            W = Weights(e["r"], x)
            need(W.N == e["N"] and list(W.S) == e["S"] and W.order() == order, "data", e)
            b = e["b"]
            under = [c for c in range(b + 1) if W.below(c, b)]
            need(W.w(b) == 2 and under == [0, b] and not W.idp(), "the point b", e)
            print("   r = %s: w(%d) = 2, and only 0 and %d are below %d" % (W.r, b, b, b))
    swap = {1: 2, 2: 1, 3: 3, 4: 4, 5: 5}
    A, B = (relations(DATA["posets_without_simplex"][k]["relations"]) for k in "AB")
    need({(swap[i], swap[j]) for i, j in A} == B, "A and B are not isomorphic")
    found, sets = steps((1, 1, 1, 1), {(1, 2), (1, 4), (2, 4)})
    need(sorted(found) == [((20, 10, 3, 2), 60), ((32, 8, 3, 2), 96)] and sets[:3] == [[2], [3], [8, 10]], "exactly two", found)
    print("x = (1,1,1,1) with 1<2, 1<4, 2<4: S_4, S_3, S_2 in %s, then %s" % (sets[:3], sorted(found)))


# 4. ------------------------------------------------------------------- reflexive simplices by their volume N
def by_volume(top):
    """All r_1 < r_2 < r_3 < r_4 that divide N = 1 + r_1 + r_2 + r_3 + r_4, for all N <= top."""
    for N in range(2, top + 1):
        div = [a for a in range(1, N) if N % a == 0]
        have = set(div)
        for a, b, c in itertools.combinations(div, 3):
            e = N - 1 - a - b - c
            if e > c and e in have:
                yield a, b, c, e


def transitive(d):
    pairs = list(itertools.combinations(range(1, d + 1), 2))
    good = []
    for k in range(1 << len(pairs)):
        rel = {p for t, p in enumerate(pairs) if k >> t & 1}
        if all((a, c) in rel for (a, b) in rel for (b2, c) in rel if b == b2):
            good.append(frozenset(rel))
    return good


def table_3():
    four = list(by_volume(2500))
    groups = {}
    for r in four:
        W = Weights(r, (1, 1, 1, 1))
        if W.idp():
            groups.setdefault(frozenset(W.order()), []).append(r)
    need(set(groups) == set(transitive(4)) and len(groups) == 40, "a poset without a simplex")
    several = {k: sorted(v) for k, v in groups.items() if len(v) > 1}
    want = {frozenset(relations(e["relations"])): sorted(map(tuple, e["r"])) for e in DATA["several_for_1111"]}
    need(several == want, "Table 3", several)
    print("x = (1,1,1,1), N <= 2500: %d reflexive simplices, the largest N is %d, %d are IDP, %d posets have one, %d have several"
          % (len(four), max(1 + sum(r) for r in four), sum(map(len, groups.values())), 40 - len(several), len(several)))
    return four


# 3. ------------------------------------------------------------------------------------ Proposition 2.2
def greatest_element(four):
    count = 0
    small = list(itertools.combinations(range(1, 60), 2)) + list(itertools.combinations(range(1, 60), 3))
    jobs = [(r, x) for r in small for x in itertools.product((1, 2), repeat=len(r))
            if all((1 + sum(a * b for a, b in zip(r, x))) % a == 0 for a in r)]
    jobs += [(r, (1, 1, 1, 1)) for r in four if sum(r) < 200]
    answers = set()
    for r, x in jobs:
        P = Weights(r, x)
        known = P.idp()
        answers.add(known)
        for y in (1, 2, 3):
            Q = Weights(tuple(r) + (P.N,), tuple(x) + (y,))
            d = len(r)
            need(Q.order() == P.order() | {(i, d + 1) for i in range(1, d + 1)}, "the new element is not the greatest", r)
            need(Q.idp() == known, "Proposition 2.2", r, x, y)
            count += 1
    need(answers == {True, False}, "the examples are all of one kind")
    print("Proposition 2.2: right in %d examples, IDP and not IDP" % count)
    pairs = 0
    for tail in itertools.product((1, 2), repeat=2):           # d = 6 from d = 4
        both = []
        for r in ((3, 6, 20, 30), (3, 12, 32, 48)):
            x = (1, 1, 1, 1)
            for y in tail:
                r, x = r + (Weights(r, x).N,), x + (y,)
            W = Weights(r, x)
            need(W.idp(), "IDP", r, x)
            both.append(W)
        need(both[0].order() == both[1].order() and both[0].x == both[1].x and both[0].r != both[1].r, "pair", tail)
        pairs += 1
    print("d = 6: %d pairs with the same x and the same poset, for example %s and %s with x = %s"
          % (pairs, both[0].r, both[1].r, both[0].x))


# 5. ----------------------------------------------------------- the seven families of the source for d = 3
def three_entries():
    seen = 0
    for a, b, c in itertools.product((1, 2, 3), repeat=3):
        A, B, C = 1 + a, 1 + b, 1 + c
        D = 1 + C * b
        seven = [(1, A, A * B), (B, 1 + a * B, (1 + a * B) * B), (B * C, 1 + a * B * C, (1 + a * B * C) * B),
                 (1, A * C, A * D), (D, C * (1 + a * D), (1 + D * a) * D),
                 (C * D, C * (1 + a * C * D), (1 + C * D * a) * D), (C, C * (1 + a * C), (1 + C * a) * D)]
        orders = set()
        for r in seven:
            W = Weights(r, (a, b, c))
            need(W.idp(), "IDP", r, (a, b, c))
            orders.add(frozenset(W.order()))
        need(orders == set(transitive(3)) and len(orders) == 7, "posets", (a, b, c))
        seen += 7
    print("d = 3, x_i <= 3: all %d vectors of the source are reflexive and IDP, one for each of the 7 posets" % seen)


if __name__ == "__main__":
    table_1()
    section_4()
    greatest_element(table_3())
    three_entries()
    need(len(transitive(5)) == 357, "number of posets for d = 5")
    print("CONFIRMED")
