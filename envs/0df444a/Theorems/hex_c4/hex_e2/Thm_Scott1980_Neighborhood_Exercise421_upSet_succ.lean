-- Prove2me | Theorems.hex_c4.hex_e2.Thm_Scott1980_Neighborhood_Exercise421_upSet_succ
-- name    : Scott1980.Neighborhood.Exercise421.upSet_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:23:35.329455+00:00
-- url     : https://prove2.me/theorems/c4e20ba8-05e6-5f80-88f9-52959451d803
-- title:
--   Exercise421: up Set succ
-- statement:
--   `[m⁺] = [m]⁺`: the recursion step of 4.13(3).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise421.lean#L122-L129
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise421.lean#L122-L129

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Tactic
import Definitions.hex_08.hex_76.Def_Scott1980_Neighborhood_Exercise421
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise421
open Scott1980.Neighborhood.Exercise414

theorem Scott1980.Neighborhood.Exercise421.upSet_succ (m : ℕ) : upSet (m + 1) = succImage (upSet m) := by sorry
