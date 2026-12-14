-- Prove2me | Theorems.hex_88.hex_36.Thm_BoundedPrimeGap_zhangLemma10_large_sieve_deviation
-- name    : BoundedPrimeGap.zhangLemma10_large_sieve_deviation
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-14T15:35:15.739704+00:00
-- url     : https://prove2.me/theorems/883657af-98b7-5dc8-9cdb-b2fbede5d7fc
-- title:
--   Zhang Lemma 10: large-sieve deviation over arithmetic progressions
-- statement:
--   Zhang (2014), Lemma 10 (§3): if beta satisfies (A2) and R <= x^{-eps} N, then
--   sum*_{r~R} sum_{l mod r}^* | sum_{n = l (r)} beta(n) - phi(r)^{-1} sum_{(n,qr)=1} beta(n) |^2
--   << tau(q) B N^2 L^{-100A}. The proof is Cauchy-Schwarz plus the large sieve.
--   This node takes the platform-proved GlobalTheory.additive_large_sieve as an
--   explicit parameter; the arithmetic progression reduction is Open.
-- source:
--   Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014)

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_58.hex_4b.Def_ZhangSieve
import Definitions.hex_63.hex_eb.Def_ZhangMainTerms
import Definitions.hex_db.hex_7b.Def_ZhangTheorem2Interface

import Definitions.hex_0e.hex_80.Def_ZhangTypeI_II_Interface
open Filter
open Topology

namespace BoundedPrimeGap

theorem zhangLemma10_large_sieve_deviation
    (hLS : ∀ (M N : ℕ) (a : ℕ → ℂ) (S : Finset ℝ) (δ : ℝ),
      0 < δ → δ ≤ 1 →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ k : ℤ, δ ≤ |x - y - k|) →
      ∑ x ∈ S, ‖∑ n ∈ Finset.Ioc M (M + N),
        a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * x)‖ ^ 2 ≤
        (1 / δ + 2 * Real.pi * N) * ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2)
    (A B : ℝ) :
    ∀ᶠ x : ℕ in atTop, ∀ (β : ℕ → ℝ) (q R N : ℕ),
      (∀ n, |β n| ≤ B) → 1 ≤ R → 1 ≤ N →
      ∑ r ∈ Finset.Icc R (2 * R), ∑ l ∈ Finset.range r,
        |(∑ n ∈ Finset.Ioc N (N + N), if n % r = l then β n else 0) -
          ((1 : ℝ) / Nat.totient r) * (∑ n ∈ Finset.Ioc N (N + N), if Nat.Coprime n (q * r) then β n else 0)| ^ 2
      ≤ (q.divisors.card : ℝ) * B ^ 2 * (N : ℝ) ^ 2 / (Real.log x) ^ (100 * A) := by
  sorry

end BoundedPrimeGap
