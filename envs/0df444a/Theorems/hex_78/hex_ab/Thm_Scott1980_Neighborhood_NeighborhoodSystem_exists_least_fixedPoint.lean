-- Prove2me | Theorems.hex_78.hex_ab.Thm_Scott1980_Neighborhood_NeighborhoodSystem_exists_least_fixedPoint
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.exists_least_fixedPoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:16:32.979351+00:00
-- url     : https://prove2.me/theorems/78ab5b21-9664-5415-b682-fa32e1dfed88
-- title:
--   Neighborhood System: exists least fixed Point
-- statement:
--   **Exercise 4.15 (Scott 1981, PRG-19).** A monotone `f : |𝒟| → |𝒟|` has a *least* fixed point.
--   (Having a maximal fixed point `m` gives a pre-fixed point `f(m) ⊑ m`; Exercise 4.13(1)'s `monoFix`
--   then constructs the least fixed point `⋂{x ∣ f(x) ⊑ x}`.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise415.lean#L77-L81
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise415.lean#L77-L81

import Definitions.hex_8d.hex_80.Def_Scott1980_Neighborhood_Exercise124
import Definitions.hex_b9.hex_89.Def_Scott1980_Neighborhood_Exercise413
import Definitions.hex_9d.hex_e3.Def_Scott1980_Neighborhood_Exercise415
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.NeighborhoodSystem

theorem Scott1980.Neighborhood.NeighborhoodSystem.exists_least_fixedPoint (f : V.Element → V.Element) (hf : Monotone f) :
    ∃ b, f b = b ∧ ∀ y, f y = y → b ≤ y := by sorry
