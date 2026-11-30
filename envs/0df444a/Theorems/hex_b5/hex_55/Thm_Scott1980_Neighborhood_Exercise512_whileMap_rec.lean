-- Prove2me | Theorems.hex_b5.hex_55.Thm_Scott1980_Neighborhood_Exercise512_whileMap_rec
-- name    : Scott1980.Neighborhood.Exercise512.whileMap_rec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:16:44.986264+00:00
-- url     : https://prove2.me/theorems/b555877f-0bc7-5d3c-af6e-cc2535ac0b81
-- title:
--   Exercise512: while Map rec
-- statement:
--   **Exercise 5.12 (Scott 1981, PRG-19).** The defining recursion of the `while`-loop:
--   `w(x) = cond(p(x), w(f(x)), x)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise512.lean#L99-L108
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise512.lean#L99-L108

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
import Definitions.hex_13.hex_d5.Def_Scott1980_Neighborhood_Exercise512
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise512
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
open Scott1980.Neighborhood.Exercise326 (cond TD)
variable {α : Type*} (V : NeighborhoodSystem α)
  (p : ApproximableMap V TD) (f : ApproximableMap V V)

theorem Scott1980.Neighborhood.Exercise512.whileMap_rec (x : V.Element) :
    (whileMap V p f).toElementMap x =
      (cond V).toElementMap
        (pair (p.toElementMap x)
          (pair ((whileMap V p f).toElementMap (f.toElementMap x)) x)) := by sorry
