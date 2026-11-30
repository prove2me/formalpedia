-- Prove2me | Theorems.hex_80.hex_e1.Thm_Scott1980_Neighborhood_Exercise514_num_succ_left_gt
-- name    : Scott1980.Neighborhood.Exercise514.num_succ_left_gt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:47:09.51475+00:00
-- url     : https://prove2.me/theorems/80e12b5f-6a70-5325-990f-120f10b94b3b
-- title:
--   Exercise514: num succ left gt
-- statement:
--   `num (n+1) b` strictly exceeds its second argument: this is what makes the decode recursion
--   terminate. `num (n+1) b = T(n+1+b) + b ≥ (n+b+1) + b > b`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise514.lean#L64-L68
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise514.lean#L64-L68

import Definitions.hex_63.hex_e8.Def_Scott1980_Neighborhood_Exercise513
import Mathlib.Data.List.Basic
import Definitions.hex_d1.hex_69.Def_Scott1980_Neighborhood_Exercise514
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise514
open Scott1980.Neighborhood.Exercise513

theorem Scott1980.Neighborhood.Exercise514.num_succ_left_gt (n b : ℕ) : b < num (n + 1) b := by sorry
