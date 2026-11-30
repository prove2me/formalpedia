-- Prove2me | Theorems.hex_aa.hex_a7.Thm_Scott1980_Neighborhood_Exercise619_lift_otimes_lift_iso_lift_prod
-- name    : Scott1980.Neighborhood.Exercise619.lift_otimes_lift_iso_lift_prod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:32:31.466784+00:00
-- url     : https://prove2.me/theorems/aaa78251-c5e4-5c05-b072-20059b2fb632
-- title:
--   Exercise619: lift otimes lift iso lift prod
-- statement:
--   **Exercise 6.26 — `𝒟_⊥ ⊗ ℰ_⊥ ≅ (𝒟 × ℰ)_⊥`** (the answer to Scott's `??`). The smash product of
--   two lifts is the lift of the product.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise626.lean#L745-L746
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise626.lean#L745-L746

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
variable {A B C : ScottSys}
variable {D E : ScottSys}

theorem Scott1980.Neighborhood.Exercise619.lift_otimes_lift_iso_lift_prod :
    (D.lift.otimes E.lift).sys ≅ᴰ (D.prod E).lift.sys := by sorry
