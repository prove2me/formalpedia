-- Prove2me | Theorems.hex_98.hex_0a.Thm_Scott1980_Neighborhood_Example43_predMap_natElem_zero
-- name    : Scott1980.Neighborhood.Example43.predMap_natElem_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:02:46.75113+00:00
-- url     : https://prove2.me/theorems/980aba42-a01d-5912-a3e2-46f90c4532cd
-- title:
--   Example43: pred Map nat Elem zero
-- statement:
--   `pred(0̂) = ⊥`: predecessor of zero is undefined.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example43.lean#L232-L233
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example43.lean#L232-L233

import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_f0.hex_1a.Def_Scott1980_Neighborhood_Example43
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example43
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.Example43.predMap_natElem_zero : predMap.toElementMap (natElem 0) = N.bot := by sorry
