-- Prove2me | Theorems.hex_79.hex_88.Thm_RecoveryStorage3SUM_Tradeoff_prime_divisors_pow
-- name    : RecoveryStorage3SUM.Tradeoff.prime_divisors_pow
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:18.275549+00:00
-- url     : https://prove2.me/theorems/7988ad3a-e4df-56a0-8481-daf145715783
-- title:
--   Lemma 2.2 (core): $P^{|S|}\le|d|$ for primes $q\ge P$ dividing $d\ne0$
-- statement:
--   Counting step behind Lemma 2.2 ([KPS25], Lem. 2.2), Section 2, p.5.
--
--   Let $d\in\mathbb Z$ with $d\ne0$, let $P\in\mathbb N$, and let $S$ be a finite set of primes such that every $q\in S$ satisfies $q\ge P$ and $q\mid d$. Then
--
--   $$P^{|S|}\le|d|.$$
--
--   Lemma 2.2 states that for distinct integers $u\ne v$ bounded by $n^{O(1)}$, a uniformly random prime from a range $[P,2P)$ satisfies $u\equiv v\pmod p$ with probability $O(\log n/P)$. Apply the bound to $d=u-v$: at most $\log|d|/\log P=O(1)$ primes of the range divide $d$. The prime number theorem gives $\Theta(P/\log P)$ primes in the range, which yields the stated probability.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 2, Lemma 2.2 (from [KPS25], Lem. 2.2), p.5

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Lemma 2.2 ([KPS25, Lem. 2.2]), core counting step, p.5: if `S` is a set of primes, each at
least `P`, all dividing the nonzero integer `d = u - v`, then `P ^ |S| ≤ |d|`; hence at most
`log |d| / log P` primes of the sampling range `[P, 2P)` make `u ≡ v (mod p)`. -/
theorem prime_divisors_pow (d : ℤ) (hd : d ≠ 0) (S : Finset ℕ) (P : ℕ)
    (hS : ∀ q ∈ S, q.Prime ∧ P ≤ q ∧ (q : ℤ) ∣ d) :
    P ^ S.card ≤ d.natAbs := by sorry

end RecoveryStorage3SUM.Tradeoff
