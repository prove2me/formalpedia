-- Prove2me | Theorems.hex_a5.hex_37.Thm_Scott1980_Neighborhood_Exercise516_tm_of_eq_two_mul_add_one
-- name    : Scott1980.Neighborhood.Exercise516.tm_of_eq_two_mul_add_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:21:36.605268+00:00
-- url     : https://prove2.me/theorems/a537c5c8-d579-57aa-b97e-8fd03178e397
-- title:
--   Exercise516: tm of eq two mul add one
-- statement:
--   The Exercise516 construction uses the tm of eq two mul add one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516Overlap.lean#L63-L64
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516Overlap.lean#L63-L64

import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
import Definitions.hex_d4.hex_31.Def_Scott1980_Neighborhood_Exercise516Overlap
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood

theorem Scott1980.Neighborhood.Exercise516.tm_of_eq_two_mul_add_one {x y : ℕ} (h : x = 2 * y + 1) : tm x = !tm y := by sorry
