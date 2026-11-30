-- Prove2me | Theorems.hex_80.hex_a5.Thm_Scott1980_Neighborhood_Exercise412_idMap_fixed
-- name    : Scott1980.Neighborhood.Exercise412.idMap_fixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:21:47.985409+00:00
-- url     : https://prove2.me/theorems/80a5f3de-9ba4-567f-8089-cd18bffa0c23
-- title:
--   Exercise412: id Map fixed
-- statement:
--   **Exercise 4.12 (Scott 1981, PRG-19).** Every element is a fixed point of the identity map
--   (so `I_T` has *many* fixed points: `⊥`, `elemZero`, `elemOne`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise412.lean#L74-L74
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise412.lean#L74-L74

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_ee.hex_59.Def_Scott1980_Neighborhood_Example12
import Definitions.hex_65.hex_ab.Def_Scott1980_Neighborhood_Exercise412
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise412
open NeighborhoodSystem ApproximableMap Example12 Example12.neighborhoodSystem

theorem Scott1980.Neighborhood.Exercise412.idMap_fixed (x : T.Element) : (idMap T).toElementMap x = x := by sorry
