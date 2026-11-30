-- Prove2me | Theorems.hex_9d.hex_d5.Thm_Scott1980_Neighborhood_ApproximableMap_fixAbove_isFixed
-- name    : Scott1980.Neighborhood.ApproximableMap.fixAbove_isFixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:47:29.700137+00:00
-- url     : https://prove2.me/theorems/9dd5aa1e-0b42-5706-bf21-190046343cc2
-- title:
--   Approximable Map: fix Above is Fixed
-- statement:
--   **Exercise 4.7 (Scott 1981, PRG-19).** `fixAbove f ha` is a fixed point: `f(x) = x`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise407.lean#L79-L99
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise407.lean#L79-L99

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_23.hex_e1.Def_Scott1980_Neighborhood_Exercise407
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap

theorem Scott1980.Neighborhood.ApproximableMap.fixAbove_isFixed (f : ApproximableMap V V) {a : V.Element} (ha : a ≤ f.toElementMap a) :
    f.toElementMap (f.fixAbove ha) = f.fixAbove ha := by sorry
