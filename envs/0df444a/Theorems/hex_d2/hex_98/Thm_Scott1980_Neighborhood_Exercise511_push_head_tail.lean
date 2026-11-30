-- Prove2me | Theorems.hex_d2.hex_98.Thm_Scott1980_Neighborhood_Exercise511_push_head_tail
-- name    : Scott1980.Neighborhood.Exercise511.push_head_tail
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:01:00.9934+00:00
-- url     : https://prove2.me/theorems/d2988657-31d3-4a9b-9c8c-323d8057068c
-- title:
--   Exercise511: push head tail
-- statement:
--   **Stack law.** `push(head z, tail z) = z` (a stack is its top pushed onto its tail).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise511.lean#L109-L112
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise511.lean#L109-L112

import Definitions.hex_9c.hex_19.Def_Scott1980_Neighborhood_Exercise316
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_c6.hex_18.Def_Scott1980_Neighborhood_Exercise511
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise511
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.Exercise511.push_head_tail (z : (iterSys V).Element) :
    (push V).toElementMap (pair ((head V).toElementMap z) ((tail V).toElementMap z)) = z := by sorry
