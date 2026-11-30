-- Prove2me | Theorems.hex_7b.hex_41.Thm_Scott1980_Neighborhood_Exercise619_liftBot_lt_liftUp
-- name    : Scott1980.Neighborhood.Exercise619.liftBot_lt_liftUp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:32:03.621319+00:00
-- url     : https://prove2.me/theorems/7b4128d6-27f0-5b43-9c90-2bc1022866ff
-- title:
--   Exercise619: lift Bot lt lift Up
-- statement:
--   The fresh bottom is *strictly* below every lifted element.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise626.lean#L173-L177
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise626.lean#L173-L177

import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Definitions.hex_e3.hex_10.Def_Scott1980_Neighborhood_Exercise626
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood.Exercise619
variable {D : NeighborhoodSystem Str}
variable {hD : ∀ X, D.mem X → X.Nonempty}

theorem Scott1980.Neighborhood.Exercise619.liftBot_lt_liftUp (x : D.Element) : liftBot D hD < liftUp (hD := hD) x := by sorry
