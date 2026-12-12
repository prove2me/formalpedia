-- Prove2me | Theorems.hex_c2.hex_a5.Thm_MonomialLift_sum_monomial_prime_power
-- name    : MonomialLift.sum_monomial_prime_power
-- status  : Proved
-- author  : @studer
-- created : 2026-12-12T10:35:21.219508+00:00
-- url     : https://prove2.me/theorems/c2a5692b-a4cc-58ac-877c-688bfdba00f7
-- title:
--   Complete monomial sums at short prime-power lifts
-- statement:
--   Let $n$ be positive and squarefree, and let $k,d,a$ be nonnegative integers with $2\le k\le d$ and $\gcd(n,ad)=1$. Then
--   $$
--   \sum_{x\bmod n^k}\exp(2\pi i ax^d/n^k)=n^{k-1}.
--   $$
--   [Vaughan, *The Hardy–Littlewood Method*, Lemma 4.4](https://doi.org/10.1017/CBO9780511470929)
-- source:
--   Monomial prime-power lifts collapse, main identity (Lean handoff L1). Prime-power precursor: R. C. Vaughan, The Hardy–Littlewood Method, 2nd ed. (1997), Lemma 4.4, https://doi.org/10.1017/CBO9780511470929

import Mathlib
open scoped BigOperators

theorem MonomialLift.sum_monomial_prime_power {n : ℕ} [NeZero n] (hsq : Squarefree n)
    (k d a : ℕ) (hk : 2 ≤ k) (hkd : k ≤ d) (h : n.Coprime (a * d)) :
    (∑ x : ZMod (n ^ k), ZMod.stdAddChar ((a : ZMod (n ^ k)) * x ^ d)) =
      ((n ^ (k - 1) : ℕ) : ℂ) := by sorry
