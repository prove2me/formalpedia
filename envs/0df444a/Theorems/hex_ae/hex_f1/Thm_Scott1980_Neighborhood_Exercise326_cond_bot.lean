-- Prove2me | Theorems.hex_ae.hex_f1.Thm_Scott1980_Neighborhood_Exercise326_cond_bot
-- name    : Scott1980.Neighborhood.Exercise326.cond_bot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:55:52.341129+00:00
-- url     : https://prove2.me/theorems/aef1ebbe-f7ea-57db-8d1b-e0a0a065195c
-- title:
--   Exercise326: cond bot
-- statement:
--   **Exercise 3.26(iii) (Scott 1981, PRG-19).** `cond(⊥, x, y) = ⊥`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise326.lean#L270-L292
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise326.lean#L270-L292

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise326
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α : Type*}
variable (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.Exercise326.cond_bot (x y : V.Element) :
    (cond V).toElementMap (pair Example23.botElt (pair x y)) = V.bot := by sorry
