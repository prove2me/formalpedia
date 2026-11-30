-- Prove2me | Theorems.hex_4e.hex_b1.Thm_Scott1980_Neighborhood_Exercise516_tailMap_consMap_strElem
-- name    : Scott1980.Neighborhood.Exercise516.tailMap_consMap_strElem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:41:09.597187+00:00
-- url     : https://prove2.me/theorems/4eb15c5a-172d-4512-b8b0-59e1b78a4a26
-- title:
--   Exercise516: tail Map cons Map str Elem
-- statement:
--   `tail(b(σ)) = σ`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516.lean#L161-L163
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516.lean#L161-L163

import Definitions.hex_31.hex_25.Def_Scott1980_Neighborhood_Exercise419
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419
variable {β : Type*}

theorem Scott1980.Neighborhood.Exercise516.tailMap_consMap_strElem (b : Bool) (σ : Str) :
    tailMap.toElementMap ((consMap b).toElementMap (strElem σ)) = strElem σ := by sorry
