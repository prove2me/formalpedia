-- Prove2me | Theorems.hex_ac.hex_a0.Thm_Scott1980_Neighborhood_Exercise512_whileMap_bot
-- name    : Scott1980.Neighborhood.Exercise512.whileMap_bot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:33:55.870953+00:00
-- url     : https://prove2.me/theorems/aca006b8-5f7c-4b44-a89c-086f53bb354e
-- title:
--   Exercise512: while Map bot
-- statement:
--   If the test diverges (`p(x) = ⊥`), the loop diverges: `w(x) = ⊥`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise512.lean#L121-L123
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise512.lean#L121-L123

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
import Definitions.hex_13.hex_d5.Def_Scott1980_Neighborhood_Exercise512
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise512
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
open Scott1980.Neighborhood.Exercise326 (cond TD)
variable {α : Type*} (V : NeighborhoodSystem α)
  (p : ApproximableMap V TD) (f : ApproximableMap V V)

theorem Scott1980.Neighborhood.Exercise512.whileMap_bot {x : V.Element} (hx : p.toElementMap x = Example23.botElt) :
    (whileMap V p f).toElementMap x = V.bot := by sorry
