-- Prove2me | Theorems.hex_90.hex_8e.Thm_Scott1980_Neighborhood_Exercise516_negMap_comp_negMap
-- name    : Scott1980.Neighborhood.Exercise516.negMap_comp_negMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:07:13.71679+00:00
-- url     : https://prove2.me/theorems/908e517c-f2fe-51ea-8e0c-e667d6019f4b
-- title:
--   Exercise516: neg Map comp neg Map
-- statement:
--   **Exercise 5.16 (Scott 1981, PRG-19).** `neg ∘ neg = id` as approximable maps: it suffices to
--   check on the finite elements `σ⊥`, `σ`, where it is `flip ∘ flip = id`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516.lean#L212-L217
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516.lean#L212-L217

import Definitions.hex_31.hex_25.Def_Scott1980_Neighborhood_Exercise419
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419
variable {β : Type*}

theorem Scott1980.Neighborhood.Exercise516.negMap_comp_negMap : negMap.comp negMap = idMap C := by sorry
