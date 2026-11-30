-- Prove2me | Theorems.hex_82.hex_41.Thm_Scott1980_Neighborhood_Exercise516_tm_of_eq_two_mul
-- name    : Scott1980.Neighborhood.Exercise516.tm_of_eq_two_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:21:30.107474+00:00
-- url     : https://prove2.me/theorems/82417b44-4afd-5129-843c-8d033a37ac20
-- title:
--   Exercise516: tm of eq two mul
-- statement:
--   The Exercise516 construction uses the tm of eq two mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516Overlap.lean#L60-L61
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516Overlap.lean#L60-L61

import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
import Definitions.hex_d4.hex_31.Def_Scott1980_Neighborhood_Exercise516Overlap
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood

theorem Scott1980.Neighborhood.Exercise516.tm_of_eq_two_mul {x y : ℕ} (h : x = 2 * y) : tm x = tm y := by sorry
