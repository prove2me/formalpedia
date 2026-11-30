-- Prove2me | Theorems.hex_bc.hex_d2.Thm_Scott1980_Neighborhood_Exercise722_mulElem_mono_right
-- name    : Scott1980.Neighborhood.Exercise722.mulElem_mono_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:46:29.901735+00:00
-- url     : https://prove2.me/theorems/bcd239cf-2282-5029-8923-b82157604caf
-- title:
--   Exercise722: mul Elem mono right
-- statement:
--   `mulElem` is monotone in its right argument.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722.lean#L339-L341
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722.lean#L339-L341

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Mathlib.Data.Set.Insert
import Definitions.hex_b3.hex_ca.Def_Scott1980_Neighborhood_Exercise722
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.Exercise722.mulElem_mono_right (x : Ssys.Element) : Monotone (mulElem x) := by sorry
