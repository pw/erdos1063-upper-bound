#!/usr/bin/env python3
"""
From-scratch checks for the construction in
    runs/erdos1063_deletion_resilient.md

There are no third-party dependencies.  The script:

1. builds the prime-power anchor S;
2. finds the simultaneous-approximation multiplier m by the literal
   pigeonhole/box proof (not by assuming Dirichlet's theorem);
3. recomputes v_p(binomial(n,k)) from Legendre's floor formula;
4. recomputes every v_p(n-j) and every valuation-transport supply; and
5. for modest examples, also constructs binomial(n,k) as a Python integer
   and performs the divisibility tests directly.

The asymptotic choice is E = ceil(k/(log k)^3).  It is deliberately very
conservative and its pigeonhole search is practical only for small k.
For larger finite stress tests we use E = floor(k/log k); the finite
construction theorem permits any E, and this choice keeps the literal box
search small while exercising all three prime classes.
"""

from __future__ import annotations

import argparse
import math
from dataclasses import dataclass
from typing import Iterable


@dataclass(frozen=True)
class SmallPrimeDatum:
    p: int
    A: int
    sigma: int
    T: int
    H: int


@dataclass(frozen=True)
class Construction:
    k: int
    E: int
    y: int
    S: int
    m: int
    n: int
    Q: int
    box_bound: int
    collision_step: int
    failure_prime: int
    small: tuple[SmallPrimeDatum, ...]
    exceptional: tuple[int, ...]
    regular: tuple[int, ...]


def primes_upto(n: int) -> list[int]:
    if n < 2:
        return []
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for p in range(2, math.isqrt(n) + 1):
        if sieve[p]:
            start = p * p
            sieve[start : n + 1 : p] = b"\x00" * (((n - start) // p) + 1)
    return [p for p in range(2, n + 1) if sieve[p]]


def max_power_exponent_at_most(limit: int, p: int) -> int:
    """Largest A >= 0 with p**A <= limit."""
    A = 0
    q = 1
    while q * p <= limit:
        q *= p
        A += 1
    return A


def vp(x: int, p: int) -> int:
    assert x > 0
    out = 0
    while x % p == 0:
        x //= p
        out += 1
    return out


def vp_factorial(k: int, p: int) -> int:
    out = 0
    q = p
    while q <= k:
        out += k // q
        q *= p
    return out


def vp_binomial_legendre(n: int, k: int, p: int) -> int:
    """Direct floor-formula computation, independent of the construction."""
    out = 0
    q = p
    while q <= n:
        out += n // q - k // q - (n - k) // q
        q *= p
    return out


def vp_binomial_carries(n: int, k: int, p: int) -> int:
    """Kummer count: one for each p**a with n mod p**a < k mod p**a."""
    out = 0
    q = p
    while q <= n:
        out += (n % q) < (k % q)
        q *= p
    return out


def signed_residue(x: int, p: int) -> int:
    """A representative of x mod p having minimum absolute value."""
    r = x % p
    if 2 * r > p:
        r -= p
    return r


def asymptotic_E(k: int) -> int:
    return max(1, math.ceil(k / (math.log(k) ** 3)))


def practical_E(k: int) -> int:
    return max(1, math.floor(k / math.log(k)))


def build_anchor(k: int, E: int) -> tuple[
    int,
    int,
    int,
    tuple[SmallPrimeDatum, ...],
    tuple[int, ...],
    tuple[int, ...],
]:
    """
    Return (y, S, failure prime, small data, exceptional primes, regular
    primes).

    For p <= y, x=n-E is forced to be divisible by p**(A+H).
    For exceptional p > y, x is forced to be divisible by p**2.
    The remaining primes are handled by simultaneous approximation.
    """
    if not (1 <= E < k):
        raise ValueError("need 1 <= E < k")

    y = max(E, math.isqrt(k))
    R = max(E, k - 1 - E)
    S = 1
    small: list[SmallPrimeDatum] = []
    exceptional: list[int] = []
    regular: list[int] = []
    primes = primes_upto(k)

    # A-sigma is the p-adic exponent of
    #     k! / (E! (k-1-E)!) = k*binomial(k-1,E).
    # Choose one prime divisor and anchor it one level beyond p**A.  This
    # makes the designated coordinate provably fail, so the construction
    # has exactly one (not merely at most one) bad index.
    failure_prime = 0
    for p in primes:
        A = max_power_exponent_at_most(k, p)
        sigma = 0
        q = 1
        for _ in range(A):
            q *= p
            sigma += (E % q) < (k % q)
        if A > sigma:
            failure_prime = p
            break
    assert failure_prime != 0

    for p in primes:
        if p <= y:
            A = max_power_exponent_at_most(k, p)
            sigma = 0
            q = 1
            for _ in range(A):
                q *= p
                sigma += (E % q) < (k % q)
            T = max_power_exponent_at_most(R, p)
            H = max(0, T - sigma)
            datum = SmallPrimeDatum(p=p, A=A, sigma=sigma, T=T, H=H)
            small.append(datum)
            exponent = A + H
            if p == failure_prime:
                exponent = max(exponent, A + 1)
            S *= p**exponent
        elif p == failure_prime:
            A = max_power_exponent_at_most(k, p)
            S *= p ** (A + 1)
        elif k % p < 2 * E:
            exceptional.append(p)
            S *= p * p
        else:
            regular.append(p)

    return (
        y,
        S,
        failure_prime,
        tuple(small),
        tuple(exceptional),
        tuple(regular),
    )


def pigeonhole_multiplier(
    S: int,
    regular: Iterable[int],
    k: int,
    E: int,
    max_boxes: int,
) -> tuple[int, int, int, int]:
    """
    Execute the simultaneous-Dirichlet pigeonhole proof literally.

    The Q**d boxes are indexed by
        floor(Q * ((t*S) mod p) / p)
    over all regular p.  A repeated box for u<t gives m=t-u and
        |signed_residue(m*S,p)| < p/Q <= E.
    """
    regular = tuple(regular)
    Q = math.ceil(k / E)
    box_bound = Q ** len(regular)
    if box_bound > max_boxes:
        raise RuntimeError(
            f"literal pigeonhole search needs {box_bound:,} boxes; "
            f"raise --max-boxes or use a larger E"
        )

    seen: dict[tuple[int, ...], int] = {}
    for t in range(box_bound + 1):
        box = tuple((Q * ((t * S) % p)) // p for p in regular)
        if box in seen:
            u = seen[box]
            m = t - u
            assert 1 <= m <= box_bound
            for p in regular:
                assert abs(signed_residue(m * S, p)) < p / Q
                assert abs(signed_residue(m * S, p)) < E
            return m, Q, box_bound, t
        seen[box] = t
    raise AssertionError("pigeonhole principle failed")


def construct(k: int, E: int, max_boxes: int) -> Construction:
    y, S, failure_prime, small, exceptional, regular = build_anchor(k, E)
    m, Q, box_bound, collision_step = pigeonhole_multiplier(
        S=S,
        regular=regular,
        k=k,
        E=E,
        max_boxes=max_boxes,
    )
    n = E + S * m
    return Construction(
        k=k,
        E=E,
        y=y,
        S=S,
        m=m,
        n=n,
        Q=Q,
        box_bound=box_bound,
        collision_step=collision_step,
        failure_prime=failure_prime,
        small=small,
        exceptional=exceptional,
        regular=regular,
    )


def verify(con: Construction, direct_comb: bool) -> dict[str, object]:
    k, n, E = con.k, con.n, con.E
    assert n >= 2 * k
    primes = primes_upto(k)

    # Recompute binomial valuations in two independent standard ways.
    vC: dict[int, int] = {}
    for p in primes:
        legendre = vp_binomial_legendre(n, k, p)
        carries = vp_binomial_carries(n, k, p)
        assert legendre == carries, (k, p, legendre, carries)
        vC[p] = legendre

    bad_by_valuation: list[int] = []
    for j in range(k):
        good = True
        for p in primes:
            factor_v = vp(n - j, p)

            # Exact dictionary, recomputed from the other k-1 factors.
            supply = sum(vp(n - i, p) for i in range(k) if i != j)
            demand = vp_factorial(k, p)
            dictionary_good = demand <= supply
            binomial_good = factor_v <= vC[p]
            assert dictionary_good == binomial_good, (k, j, p)

            if not binomial_good:
                good = False
        if not good:
            bad_by_valuation.append(j)

    assert bad_by_valuation == [E], (
        k,
        E,
        bad_by_valuation,
    )

    bad_direct: list[int] | None = None
    if direct_comb:
        C = math.comb(n, k)
        bad_direct = [j for j in range(k) if C % (n - j) != 0]
        assert bad_direct == bad_by_valuation

    return {
        "k": k,
        "E": E,
        "n": n,
        "m": con.m,
        "Q": con.Q,
        "regular_prime_count": len(con.regular),
        "exceptional_prime_count": len(con.exceptional),
        "box_bound": con.box_bound,
        "collision_step": con.collision_step,
        "failure_prime": con.failure_prime,
        "bad_indices": bad_by_valuation,
        "direct_comb_bad_indices": bad_direct,
    }


def print_result(result: dict[str, object]) -> None:
    print(
        "k={k:3d} E={E:3d} n={n} m={m} Q={Q} "
        "regular={regular_prime_count} exceptional={exceptional_prime_count} "
        "boxes={box_bound} collision_at={collision_step} "
        "failure_p={failure_prime} bad={bad_indices} "
        "direct={direct_comb_bad_indices}".format(**result)
    )


def run_default_suite(max_boxes: int) -> None:
    # These use the exact asymptotic parameter rule.
    for k in (10, 13, 16, 19, 23):
        con = construct(k, asymptotic_E(k), max_boxes)
        print_result(verify(con, direct_comb=True))

    # Larger stress tests use a practical E but the identical finite theorem.
    for k in (60, 100, 125, 150, 175, 200, 250):
        con = construct(k, practical_E(k), max_boxes)
        print_result(verify(con, direct_comb=(k <= 100)))


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--k", type=int, help="construct and verify one k")
    parser.add_argument("--E", type=int, help="excused index/scale for --k")
    parser.add_argument(
        "--max-boxes",
        type=int,
        default=10_000_000,
        help="maximum boxes in the literal pigeonhole search",
    )
    parser.add_argument(
        "--direct-comb",
        action="store_true",
        help="also build math.comb(n,k) and test remainders directly",
    )
    args = parser.parse_args()

    if args.k is None:
        run_default_suite(args.max_boxes)
        return

    E = args.E if args.E is not None else asymptotic_E(args.k)
    con = construct(args.k, E, args.max_boxes)
    print_result(verify(con, direct_comb=args.direct_comb))


if __name__ == "__main__":
    main()
