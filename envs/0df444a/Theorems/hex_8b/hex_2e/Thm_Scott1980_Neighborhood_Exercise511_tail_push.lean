-- Prove2me | Theorems.hex_8b.hex_2e.Thm_Scott1980_Neighborhood_Exercise511_tail_push
-- name    : Scott1980.Neighborhood.Exercise511.tail_push
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:40:31.000849+00:00
-- url     : https://prove2.me/theorems/8b2e4554-2c07-5f5b-ad1d-0983cd8bdb83
-- title:
--   Exercise511: tail push
-- statement:
--   **Stack law.** `tail(push(x, s)) = s`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise511.lean#L104-L106
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise511.lean#L104-L106

import Definitions.hex_9c.hex_19.Def_Scott1980_Neighborhood_Exercise316
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_c6.hex_18.Def_Scott1980_Neighborhood_Exercise511
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise511
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.Exercise511.tail_push (x : V.Element) (s : (iterSys V).Element) :
    (tail V).toElementMap ((push V).toElementMap (pair x s)) = s := by sorry
