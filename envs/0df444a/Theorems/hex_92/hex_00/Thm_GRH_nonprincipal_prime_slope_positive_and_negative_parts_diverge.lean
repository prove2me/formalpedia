-- Prove2me | Theorems.hex_92.hex_00.Thm_GRH_nonprincipal_prime_slope_positive_and_negative_parts_diverge
-- name    : GRH.nonprincipal_prime_slope_positive_and_negative_parts_diverge
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T02:24:47.624645+00:00
-- url     : https://prove2.me/theorems/9200e7d1-461b-4809-bc4f-95fac8c3ff16
-- title:
--   Both signs of the reciprocal prime slope have divergent partial sums for each nonprincipal character
-- statement:
--   For a fixed nonprincipal Dirichlet character, form the real prime coefficients log(p) times Re(chi(p)) divided by p. The sums of their positive parts and of their negative parts both tend to positive infinity. This tests any estimate of the corrected prime slopes that first separates the prime terms by sign.
-- source:
--   Mathlib MulChar.sum_eq_zero_of_ne_one and ArithmeticFunction.vonMangoldt.not_summable_residueClass_prime_div at 0df444a360eaa60ab8c11dca51a86af692955474. The signed-prime frontier is https://prove2.me/theorems/ba6d43a5-a1ac-42c8-9d2e-bf1831d487db.

import Mathlib
open Finset ArithmeticFunction

theorem GRH.nonprincipal_prime_slope_positive_and_negative_parts_diverge (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    let a : ℕ → ℝ := fun n => if n.Prime then Real.log n * (χ (n : ZMod q)).re / n else 0
    Filter.Tendsto (fun N : ℕ => ∑ n ∈ range N, max (a n) 0) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun N : ℕ => ∑ n ∈ range N, max (-(a n)) 0) Filter.atTop Filter.atTop := by sorry
