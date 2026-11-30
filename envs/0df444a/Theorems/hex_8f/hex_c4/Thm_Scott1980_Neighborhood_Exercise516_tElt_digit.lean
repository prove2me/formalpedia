-- Prove2me | Theorems.hex_8f.hex_c4.Thm_Scott1980_Neighborhood_Exercise516_tElt_digit
-- name    : Scott1980.Neighborhood.Exercise516.tElt_digit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:55:12.588519+00:00
-- url     : https://prove2.me/theorems/8fc4a862-9753-5961-8f80-58f47b75c460
-- title:
--   Exercise516: t Elt digit
-- statement:
--   **Property (a), digit form.** The `n`-th digit of `t` is `tm n` (the parity of the binary digits
--   of `n`): the length-`(n+1)` prefix of `t` is `tmList n ++ [tm n]`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean#L286-L288
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean#L286-L288

import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
import Mathlib.Data.Nat.Bits
import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419

theorem Scott1980.Neighborhood.Exercise516.tElt_digit (n : ℕ) : strBot (tmList n ++ [tm n]) ≤ tElt := by sorry
