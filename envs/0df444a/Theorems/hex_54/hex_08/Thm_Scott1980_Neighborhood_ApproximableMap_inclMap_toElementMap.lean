-- Prove2me | Theorems.hex_54.hex_08.Thm_Scott1980_Neighborhood_ApproximableMap_inclMap_toElementMap
-- name    : Scott1980.Neighborhood.ApproximableMap.inclMap_toElementMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:10:42.287558+00:00
-- url     : https://prove2.me/theorems/5408293a-13c5-5163-9132-fbc675254049
-- title:
--   Approximable Map: incl Map to Element Map
-- statement:
--   The inclusion's elementwise action is `embed a` (Exercise 4.10).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise411.lean#L99-L107
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise411.lean#L99-L107

import Definitions.hex_23.hex_e1.Def_Scott1980_Neighborhood_Exercise407
import Definitions.hex_a6.hex_d2.Def_Scott1980_Neighborhood_Exercise410
import Definitions.hex_43.hex_28.Def_Scott1980_Neighborhood_Exercise411
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap

theorem Scott1980.Neighborhood.ApproximableMap.inclMap_toElementMap (a : V.Element) (g : (relSystem a).Element) :
    (inclMap a).toElementMap g = embed a g := by sorry
