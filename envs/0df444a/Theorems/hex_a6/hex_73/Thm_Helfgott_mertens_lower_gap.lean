-- Prove2me | Theorems.hex_a6.hex_73.Thm_Helfgott_mertens_lower_gap
-- name    : Helfgott.mertens_lower_gap
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T04:59:23.709755+00:00
-- url     : https://prove2.me/theorems/a6732ec5-f3e1-532d-a7bc-9e45c99cd750
-- title:
--   Mertens lower bound: log x - log(3/sqrt 2) <= sum Lambda(n)/n (gap)
-- statement:
--   Explicit Mertens lower bound $\log x-\log(3/\sqrt2)\le\sum_{n\le x}\Lambda(n)/n$ for $x\ge1$, an ingredient of Helfgott\'s explicit Chebyshev estimates. Kernel gap.
-- source:
--   Helfgott arXiv:1501.05438, RSBounds Prelim/PsiHelfgott.lean.

import Mathlib

open Finset
open scoped ArithmeticFunction.vonMangoldt

namespace Helfgott

theorem mertens_lower_gap (x : ℝ) (hx : 1 ≤ x) :
    Real.log x - Real.log (3 / √(2 : ℝ)) ≤
      ∑ n ∈ Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) / n := by sorry

end Helfgott
