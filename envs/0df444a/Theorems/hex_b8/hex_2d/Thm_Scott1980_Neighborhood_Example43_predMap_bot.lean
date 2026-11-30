-- Prove2me | Theorems.hex_b8.hex_2d.Thm_Scott1980_Neighborhood_Example43_predMap_bot
-- name    : Scott1980.Neighborhood.Example43.predMap_bot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:03:06.365427+00:00
-- url     : https://prove2.me/theorems/b82d2940-8971-5984-95db-58ca96ed0f70
-- title:
--   Example43: pred Map bot
-- statement:
--   `pred(⊥) = ⊥`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example43.lean#L236-L237
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example43.lean#L236-L237

import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_f0.hex_1a.Def_Scott1980_Neighborhood_Example43
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example43
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.Example43.predMap_bot : predMap.toElementMap N.bot = N.bot := by sorry
