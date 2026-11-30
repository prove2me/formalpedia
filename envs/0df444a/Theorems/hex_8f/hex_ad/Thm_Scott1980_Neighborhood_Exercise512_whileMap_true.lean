-- Prove2me | Theorems.hex_8f.hex_ad.Thm_Scott1980_Neighborhood_Exercise512_whileMap_true
-- name    : Scott1980.Neighborhood.Exercise512.whileMap_true
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:32:14.859186+00:00
-- url     : https://prove2.me/theorems/8fad74bd-9df8-5be6-a296-2ea88bbbafab
-- title:
--   Exercise512: while Map true
-- statement:
--   If the test holds (`p(x) = true`), the loop runs the body: `w(x) = w(f(x))`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise512.lean#L111-L113
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise512.lean#L111-L113

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
import Definitions.hex_13.hex_d5.Def_Scott1980_Neighborhood_Exercise512
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise512
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
open Scott1980.Neighborhood.Exercise326 (cond TD)
variable {α : Type*} (V : NeighborhoodSystem α)
  (p : ApproximableMap V TD) (f : ApproximableMap V V)

theorem Scott1980.Neighborhood.Exercise512.whileMap_true {x : V.Element} (hx : p.toElementMap x = Example23.trueElt) :
    (whileMap V p f).toElementMap x = (whileMap V p f).toElementMap (f.toElementMap x) := by sorry
