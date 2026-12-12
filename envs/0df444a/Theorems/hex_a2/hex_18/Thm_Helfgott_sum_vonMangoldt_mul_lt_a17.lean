-- Prove2me | Theorems.hex_a2.hex_18.Thm_Helfgott_sum_vonMangoldt_mul_lt_a17
-- name    : Helfgott.sum_vonMangoldt_mul_lt_a17
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-11T12:38:20.599293+00:00
-- url     : https://prove2.me/theorems/a21821e6-0925-5619-9535-ee0eef7f29cb
-- title:
--   [H,(2.17)] sum_{n<=y} Lambda(n) n < 1.0008 y^2/2 for y >= 2.5e7
-- statement:
--   ## Helfgott (2.17): $\sum_{n\le y}\Lambda(n)\,n < 1.0008\,y^{2}/2$ for $y\ge 2.5\cdot10^{7}$
--
--   For every real $y \ge 2.5\cdot 10^{7}$,
--   $$\sum_{n\le y}\Lambda(n)\,n\ <\ \frac{1.0008\,y^{2}}{2}.$$
--
--   This is [H, (2.17)], obtained from the same $\psi$ input as (2.14) by partial summation; the minor arcs use it at $y\ge 2.7\cdot10^{7}$. It is taken as a decomposition node because its repository proof goes through the unavailable `RSBounds` package.

import Mathlib

open Finset

namespace Helfgott

theorem sum_vonMangoldt_mul_lt_a17 (y : ℝ) (hy : 2.5e7 ≤ y) :
    ∑ n ∈ Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) * n < 1.0008 * y ^ 2 / 2 := by sorry

end Helfgott
