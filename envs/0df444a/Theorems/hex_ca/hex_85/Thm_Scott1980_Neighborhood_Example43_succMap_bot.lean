-- Prove2me | Theorems.hex_ca.hex_85.Thm_Scott1980_Neighborhood_Example43_succMap_bot
-- name    : Scott1980.Neighborhood.Example43.succMap_bot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:02:13.977931+00:00
-- url     : https://prove2.me/theorems/ca85932d-a895-4b75-b69b-5935a7a6886d
-- title:
--   Example43: succ Map bot
-- statement:
--   `succ(⊥) = ⊥`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example43.lean#L214-L215
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example43.lean#L214-L215

import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_f0.hex_1a.Def_Scott1980_Neighborhood_Example43
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example43
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.Example43.succMap_bot : succMap.toElementMap N.bot = N.bot := by sorry
