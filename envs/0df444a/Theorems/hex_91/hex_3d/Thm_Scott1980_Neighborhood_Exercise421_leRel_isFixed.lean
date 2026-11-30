-- Prove2me | Theorems.hex_91.hex_3d.Thm_Scott1980_Neighborhood_Exercise421_leRel_isFixed
-- name    : Scott1980.Neighborhood.Exercise421.leRel_isFixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:09.65719+00:00
-- url     : https://prove2.me/theorems/913d050d-cc29-5bbb-aab8-7bf4dfb8c823
-- title:
--   Exercise421: le Rel is Fixed
-- statement:
--   **Exercise 4.21 (Scott 1981, PRG-19).** `≤` solves Scott's fixed-point equation.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise421.lean#L63-L73
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise421.lean#L63-L73

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Tactic
import Definitions.hex_08.hex_76.Def_Scott1980_Neighborhood_Exercise421
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise421
open Scott1980.Neighborhood.Exercise414

theorem Scott1980.Neighborhood.Exercise421.leRel_isFixed : leOp leRel = leRel := by sorry
