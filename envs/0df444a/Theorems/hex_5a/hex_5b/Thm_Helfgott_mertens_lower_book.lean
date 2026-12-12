-- Prove2me | Theorems.hex_5a.hex_5b.Thm_Helfgott_mertens_lower_book
-- name    : Helfgott.mertens_lower_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-11T22:37:23.987825+00:00
-- url     : https://prove2.me/theorems/5a5befeb-1a92-554f-9bbe-7d731e007311
-- statement:
--   Lower bound $\\log x-\\log(3/\\sqrt2)\\le\\sum_{n\\le x}\\Lambda(n)/n$ for $x\\ge1$ ([H], (2.13)).

import Mathlib

open Finset
open scoped ArithmeticFunction.vonMangoldt

namespace Helfgott

theorem mertens_lower_book (x : ℝ) (hx : 1 ≤ x) :
    Real.log x - Real.log (3 / √2) ≤
      ∑ n ∈ Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) / n := by sorry

end Helfgott
