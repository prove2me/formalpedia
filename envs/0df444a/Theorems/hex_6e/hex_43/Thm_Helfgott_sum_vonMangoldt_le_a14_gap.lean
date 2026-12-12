-- Prove2me | Theorems.hex_6e.hex_43.Thm_Helfgott_sum_vonMangoldt_le_a14_gap
-- name    : Helfgott.sum_vonMangoldt_le_a14_gap
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T04:59:26.289645+00:00
-- url     : https://prove2.me/theorems/6e43a0ce-6ff2-56ed-8e8e-da9525536e86
-- title:
--   Explicit psi bound: sum Lambda(n) <= 1.0004 y for y >= 2.5e7 (gap)
-- statement:
--   Explicit Chebyshev estimate $\sum_{n\le y}\Lambda(n)\le 1.0004\,y$ for $y\ge2.5\times10^7$, from Helfgott\'s RSBounds HelfgottPsiBoundsFinal under finite RH verified by Platt. Kernel gap.
-- source:
--   Helfgott arXiv:1501.05438, (2.17); RSBounds Prelim/PsiHelfgott.lean.

import Mathlib

open Finset
open scoped ArithmeticFunction.vonMangoldt

namespace Helfgott

theorem sum_vonMangoldt_le_a14_gap (y : ℝ) (hy : 2.5e7 ≤ y) :
    ∑ n ∈ Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) ≤ 1.0004 * y := by sorry

end Helfgott
