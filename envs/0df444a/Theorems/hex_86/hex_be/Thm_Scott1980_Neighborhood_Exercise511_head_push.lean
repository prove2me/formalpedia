-- Prove2me | Theorems.hex_86.hex_be.Thm_Scott1980_Neighborhood_Exercise511_head_push
-- name    : Scott1980.Neighborhood.Exercise511.head_push
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:38:21.47614+00:00
-- url     : https://prove2.me/theorems/86beb52d-aa4f-5678-b26a-9313e62c11ac
-- title:
--   Exercise511: head push
-- statement:
--   **Stack law.** `head(push(x, s)) = x`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise511.lean#L99-L101
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise511.lean#L99-L101

import Definitions.hex_9c.hex_19.Def_Scott1980_Neighborhood_Exercise316
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_c6.hex_18.Def_Scott1980_Neighborhood_Exercise511
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise511
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.Exercise511.head_push (x : V.Element) (s : (iterSys V).Element) :
    (head V).toElementMap ((push V).toElementMap (pair x s)) = x := by sorry
