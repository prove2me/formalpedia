-- Prove2me | Theorems.hex_ae.hex_87.Thm_Scott1980_Neighborhood_Exercise317_fg_le_id
-- name    : Scott1980.Neighborhood.Exercise317.fg_le_id
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:30:38.839022+00:00
-- url     : https://prove2.me/theorems/ae87ae4d-f15b-55d9-9dde-4662c80dda2f
-- title:
--   Exercise317: fg le id
-- statement:
--   **Exercise 3.17 — `f` is a section of `g`.** `f ∘ g ⊑ I_{T^∞}`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise317.lean#L216-L221
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise317.lean#L216-L221

import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_9c.hex_19.Def_Scott1980_Neighborhood_Exercise316
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_70.hex_50.Def_Scott1980_Neighborhood_Exercise317
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise317
open Scott1980.Neighborhood NeighborhoodSystem ExampleB ApproximableMap

theorem Scott1980.Neighborhood.Exercise317.fg_le_id : f.comp g ≤ idMap (iterSys T) := by sorry
