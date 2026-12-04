#!/usr/bin/env python3
"""Labelled, unsymmetrised model of the 5-vertex certificate (exact integers).

W10(bits) with bits = (b01,b02,b03,b04,b12,b13,b14,b23,b24,b34) is
   2^88*(5000*[b01] - 2501)
 + 5000*Q3(type=(b01,b02,b12); flag3=(b03,b13,b23); flag4=(b04,b14,b24))
 + 5000*Q1(flag(1,2)=(b01,b02,b12); flag(3,4)=(b03,b04,b34))
 + [b01 b02 b12] * 10*2^44 * lam(b03,b13,b23) * (703 - 500*(b04+b14+b24))
Claim checked here:  for every labelled graph on 5 vertices, sum over the 120 permutations of W10 <= 0,
and the maximum equals 120*5000*2^88*(delta - 1/5000) with delta the certificate's value.
"""
import itertools, json, os, sys
from fractions import Fraction

CERT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'cert_N5_T14060.json')


def load():
    cert = json.load(open(CERT))
    assert cert['N'] == 5 and cert['T'] == [703, 500] and cert['bits'] == 44 and cert['psd'] == []
    L3 = {}
    L1 = None
    for blk in cert['std']:
        if blk['s'] == 3:
            assert blk['u'] == 1
            L3[blk['sigma']] = blk['L']
        else:
            assert blk['s'] == 1 and blk['u'] == 2 and blk['sigma'] == 0
            L1 = blk['L']
    lam = cert['lin']
    delta = Fraction(cert['delta'][0], cert['delta'][1])
    return L3, L1, lam, delta


def gram(L):
    return [[sum(x * y for x, y in zip(a, b)) for b in L] for a in L]


L3, L1, LAM, DELTA = load()
G3 = {s: gram(L) for s, L in L3.items()}
G1 = gram(L1)
K88 = 1 << 88
K44 = 1 << 44


def flag1(x01, x02, x12):  # canonical index of a (1 labelled + 2 unlabelled) flag
    return (x01 + x02) + 3 * x12


def W10(b01, b02, b03, b04, b12, b13, b14, b23, b24, b34):
    w = K88 * (5000 * b01 - 2501)
    sigma = b01 + 2 * b02 + 4 * b12
    if sigma in G3:
        w += 5000 * G3[sigma][b03 + 2 * b13 + 4 * b23][b04 + 2 * b14 + 4 * b24]
    w += 5000 * G1[flag1(b01, b02, b12)][flag1(b03, b04, b34)]
    if b01 and b02 and b12:
        w += 10 * K44 * LAM[b03 + 2 * b13 + 4 * b23] * (703 - 500 * (b04 + b14 + b24))
    return w


PAIRS = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
PERMS = list(itertools.permutations(range(5)))


def symsum(bits):
    B = [[0] * 5 for _ in range(5)]
    for (i, j), b in zip(PAIRS, bits):
        B[i][j] = B[j][i] = b
    return sum(W10(*[B[p[i]][p[j]] for (i, j) in PAIRS]) for p in PERMS)


if __name__ == '__main__':
    best = None
    for bits in itertools.product((0, 1), repeat=10):
        v = symsum(bits)
        if best is None or v > best[0]:
            best = (v, bits)
    target = 120 * 5000 * K88 * (DELTA - Fraction(1, 5000))
    print('max symmetrised sum =', best[0], 'at', best[1])
    print('120*5000*2^88*(delta-1/5000) =', target)
    assert Fraction(best[0]) == target and best[0] < 0
    print('OK: all 1024 labelled graphs satisfy the scaled inequality; delta =', float(DELTA))
    print('lam >= 0:', all(x >= 0 for x in LAM))
    print('max |L| bits:', max(abs(x) for L in list(L3.values()) + [L1] for r in L for x in r).bit_length())
