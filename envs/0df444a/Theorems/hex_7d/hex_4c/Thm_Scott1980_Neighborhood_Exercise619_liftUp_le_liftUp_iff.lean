-- Prove2me | Theorems.hex_7d.hex_4c.Thm_Scott1980_Neighborhood_Exercise619_liftUp_le_liftUp_iff
-- name    : Scott1980.Neighborhood.Exercise619.liftUp_le_liftUp_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:31:58.401631+00:00
-- url     : https://prove2.me/theorems/7d4ca135-33ba-5dba-af98-4a8436785bbc
-- title:
--   Exercise619: lift Up le lift Up iff
-- statement:
--   `liftUp` is an order embedding: `liftUp x ⊑ liftUp y ↔ x ⊑ y`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise626.lean#L160-L170
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise626.lean#L160-L170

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

theorem Scott1980.Neighborhood.Exercise619.liftUp_le_liftUp_iff {x y : D.Element} :
    liftUp (hD := hD) x ≤ liftUp (hD := hD) y ↔ x ≤ y := by sorry
