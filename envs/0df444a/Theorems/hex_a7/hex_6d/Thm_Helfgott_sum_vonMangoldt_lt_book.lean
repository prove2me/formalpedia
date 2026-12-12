-- Prove2me | Theorems.hex_a7.hex_6d.Thm_Helfgott_sum_vonMangoldt_lt_book
-- name    : Helfgott.sum_vonMangoldt_lt_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-11T22:37:22.713195+00:00
-- url     : https://prove2.me/theorems/a76dfa25-8680-5946-afd5-b0e66d3969ac
-- statement:
--   Chebyshev-type upper bound $\\psi(y)=\\sum_{n\\le y}\\Lambda(n)<1.03883\\,y$ for all $y>0$ ([H], eq. (2.20)-type bound used in Type I2 large $\\delta$).

import Mathlib

open Finset

namespace Helfgott

theorem sum_vonMangoldt_lt_book (y : ℝ) (hy : 0 < y) :
    ∑ n ∈ Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) < 1.03883 * y := by sorry

end Helfgott
