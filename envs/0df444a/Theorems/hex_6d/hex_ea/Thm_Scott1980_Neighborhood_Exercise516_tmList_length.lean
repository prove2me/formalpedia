-- Prove2me | Theorems.hex_6d.hex_ea.Thm_Scott1980_Neighborhood_Exercise516_tmList_length
-- name    : Scott1980.Neighborhood.Exercise516.tmList_length
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:14:29.525769+00:00
-- url     : https://prove2.me/theorems/6dea1b68-8014-5c71-9bf9-aaf000165129
-- title:
--   Exercise516: tm List length
-- statement:
--   The Exercise516 construction uses the tm List length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean#L173-L174
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean#L173-L174

import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
import Mathlib.Data.Nat.Bits
import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419

theorem Scott1980.Neighborhood.Exercise516.tmList_length (n : ℕ) : (tmList n).length = n := by sorry
