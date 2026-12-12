-- Prove2me | Theorems.hex_60.hex_7f.Thm_Helfgott_sum_vonMangoldt_div_ge_log_low_book
-- name    : Helfgott.sum_vonMangoldt_div_ge_log_low_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T01:56:58.009099+00:00
-- url     : https://prove2.me/theorems/607f839f-334a-5839-8090-581c47c1aa9b
-- title:
--   Helfgott.sum_vonMangoldt_div_ge_log_low_book
-- statement:
--   The Chebyshev-type lower bound log x - log(3/sqrt 2) <= sum_{n<=x} Lambda(n)/n, used as hypothesis hLow in the Type I,2 estimate.

import Mathlib

open Finset

namespace Helfgott

theorem sum_vonMangoldt_div_ge_log_low_book (x : ℝ) (hx : 1 ≤ x) :
    Real.log x - Real.log (3 / √2) ≤
      ∑ n ∈ Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) / n := by sorry

end Helfgott
