-- Prove2me | Theorems.hex_9c.hex_6c.Thm_Scott1980_Neighborhood_Example43_zeroMap_natElem_zero
-- name    : Scott1980.Neighborhood.Example43.zeroMap_natElem_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:03:25.533749+00:00
-- url     : https://prove2.me/theorems/9c6ccf68-d35e-50a6-bec4-d886556db079
-- title:
--   Example43: zero Map nat Elem zero
-- statement:
--   `zero(0̂) = true`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example43.lean#L253-L254
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example43.lean#L253-L254

import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_f0.hex_1a.Def_Scott1980_Neighborhood_Example43
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example43
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.Example43.zeroMap_natElem_zero : zeroMap.toElementMap (natElem 0) = Example23.trueElt := by sorry
