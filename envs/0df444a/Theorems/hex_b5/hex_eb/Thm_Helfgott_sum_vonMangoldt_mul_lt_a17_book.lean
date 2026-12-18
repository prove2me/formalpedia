-- Prove2me | Theorems.hex_b5.hex_eb.Thm_Helfgott_sum_vonMangoldt_mul_lt_a17_book
-- name    : Helfgott.sum_vonMangoldt_mul_lt_a17_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T10:57:45.541198+00:00
-- url     : https://prove2.me/theorems/b5eb3f8f-471e-5c79-85d8-8f19369923e9
-- title:
--   Helfgott.sum_vonMangoldt_mul_lt_a17_book
-- statement:
--   Weighted upper bound $\sum_{n\le y}\Lambda(n)n < 1.0008\,y^2/2$ for $y\ge 2.5\cdot10^7$ (Helfgott (2.17)).

import Mathlib
open Finset Real
open ArithmeticFunction (vonMangoldt)
open scoped ArithmeticFunction.vonMangoldt

namespace Helfgott

/-- **[H, (2.17)]**: `∑_{n ≤ y} Λ(n) n < 1.0008 y²/2` for `y ≥ 2.5·10⁷`. -/
theorem sum_vonMangoldt_mul_lt_a17_book :
    ∀ y : ℝ, 2.5e7 ≤ y →
      ∑ n ∈ Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) * n < 1.0008 * y ^ 2 / 2 := by sorry

end Helfgott
