-- Prove2me | Theorems.hex_be.hex_4d.Thm_Scott1980_Neighborhood_Exercise511_iterProdIso_apply
-- name    : Scott1980.Neighborhood.Exercise511.iterProdIso_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:04:25.427073+00:00
-- url     : https://prove2.me/theorems/be4df3f7-4ed2-5c32-b4e8-28a156ea7d5f
-- title:
--   Exercise511: iter Prod Iso apply
-- statement:
--   `iterProdIso` reads a stack as its head together with the tail sequence.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise511.lean#L61-L62
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise511.lean#L61-L62

import Definitions.hex_9c.hex_19.Def_Scott1980_Neighborhood_Exercise316
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_c6.hex_18.Def_Scott1980_Neighborhood_Exercise511
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise511
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.Exercise511.iterProdIso_apply (z : (iterSys V).Element) :
    iterProdIso V z = pair (component z 0) (ofSeq (fun n => component z (n + 1))) := by sorry
