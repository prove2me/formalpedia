-- Prove2me | Theorems.hex_a8.hex_f8.Thm_Helfgott_sum_vonMangoldt_mul_lt_a17_gap
-- name    : Helfgott.sum_vonMangoldt_mul_lt_a17_gap
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T04:59:23.618403+00:00
-- url     : https://prove2.me/theorems/a8f82ccb-8a7b-5dfb-ba75-47447752a4c5
-- title:
--   Explicit weighted psi bound: sum Lambda(n)*n < 1.0008 y^2/2 for y >= 2.5e7 (gap)
-- statement:
--   Explicit estimate $\sum_{n\le y}\Lambda(n)n < 1.0008\,y^2/2$ for $y\ge2.5\times10^7$, from Helfgott\'s RSBounds HelfgottPsiBoundsFinal under finite RH verified by Platt. Kernel gap.
-- source:
--   Helfgott arXiv:1501.05438, (2.17); RSBounds Prelim/PsiHelfgott.lean.

import Mathlib

open Finset
open scoped ArithmeticFunction.vonMangoldt

namespace Helfgott

theorem sum_vonMangoldt_mul_lt_a17_gap (y : ℝ) (hy : 2.5e7 ≤ y) :
    ∑ n ∈ Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) * n < 1.0008 * y ^ 2 / 2 := by sorry

end Helfgott
