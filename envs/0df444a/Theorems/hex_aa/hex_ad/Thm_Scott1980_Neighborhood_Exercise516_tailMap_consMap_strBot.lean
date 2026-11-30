-- Prove2me | Theorems.hex_aa.hex_ad.Thm_Scott1980_Neighborhood_Exercise516_tailMap_consMap_strBot
-- name    : Scott1980.Neighborhood.Exercise516.tailMap_consMap_strBot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:39:44.497675+00:00
-- url     : https://prove2.me/theorems/aaad2650-66a9-5f3a-9f6b-536a77d60741
-- title:
--   Exercise516: tail Map cons Map str Bot
-- statement:
--   `tail(b(σ⊥)) = σ⊥`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516.lean#L156-L158
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516.lean#L156-L158

import Definitions.hex_31.hex_25.Def_Scott1980_Neighborhood_Exercise419
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419
variable {β : Type*}

theorem Scott1980.Neighborhood.Exercise516.tailMap_consMap_strBot (b : Bool) (σ : Str) :
    tailMap.toElementMap ((consMap b).toElementMap (strBot σ)) = strBot σ := by sorry
