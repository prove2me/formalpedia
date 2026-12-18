-- Prove2me | Theorems.hex_c1.hex_10.Thm_Helfgott_psi_bundle_book
-- name    : Helfgott.psi_bundle_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T12:32:28.958103+00:00
-- url     : https://prove2.me/theorems/c110793e-8c1d-566b-9733-bf4283ab4467
-- title:
--   psi bundle
-- statement:
--   five psi estimates bundled (2.14/2.17/2.13/2.10-low)

import Mathlib
import Theorems.hex_a7.hex_6d.Thm_Helfgott_sum_vonMangoldt_lt_book

open Finset Real

namespace Helfgott

/-- Bundle of the five psi/von-Mangoldt estimates used by the Type I2 and Type II
first-choice estimates: (2.14), (2.17), (2.13), (2.10-lower) and psi(x) < 1.03883 x. -/
theorem psi_bundle_book :
    (∀ y : ℝ, 0 < y →
        ∑ n ∈ Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) < 1.03883 * y) ∧
    (∀ x : ℝ, 1 ≤ x → Real.log x - Real.log (3 / √2) ≤
        ∑ n ∈ Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) / n) ∧
    (∀ y : ℝ, 2.5e7 ≤ y →
        ∑ n ∈ Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) ≤ 1.0004 * y) ∧
    (∀ y : ℝ, 2.5e7 ≤ y →
        ∑ n ∈ Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) * n < 1.0008 * y ^ 2 / 2) ∧
    (∀ x : ℝ, 1 ≤ x →
        ∑ n ∈ Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) / n ≤ Real.log x) := by
  sorry

end Helfgott
