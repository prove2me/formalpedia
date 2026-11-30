-- Prove2me | Theorems.hex_7b.hex_b1.Thm_Scott1980_Neighborhood_Exercise511_map_rec
-- name    : Scott1980.Neighborhood.Exercise511.map_rec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:33:27.056367+00:00
-- url     : https://prove2.me/theorems/7bb1e281-5343-5bb9-88c9-0639e76c9103
-- title:
--   Exercise511: map rec
-- statement:
--   **Exercise 5.11 (Scott 1981, PRG-19).** The recursion defining `map`:
--   `map(s, x) = push((head s)(x), map(tail s, x))`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise511.lean#L188-L197
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise511.lean#L188-L197

import Definitions.hex_9c.hex_19.Def_Scott1980_Neighborhood_Exercise316
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_c6.hex_18.Def_Scott1980_Neighborhood_Exercise511
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise511
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.Exercise511.map_rec (s : (iterSys (funSpace V V)).Element) (x : V.Element) :
    (mapMap V).toElementMap (pair s x) =
      (push V).toElementMap
        (pair ((toApproxMap ((head (funSpace V V)).toElementMap s)).toElementMap x)
          ((mapMap V).toElementMap (pair ((tail (funSpace V V)).toElementMap s) x))) := by sorry
