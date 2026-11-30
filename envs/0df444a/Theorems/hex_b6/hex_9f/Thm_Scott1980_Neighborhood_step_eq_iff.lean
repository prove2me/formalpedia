-- Prove2me | Theorems.hex_b6.hex_9f.Thm_Scott1980_Neighborhood_step_eq_iff
-- name    : Scott1980.Neighborhood.step_eq_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:09:55.298897+00:00
-- url     : https://prove2.me/theorems/b69fdd61-3e17-59b6-bb9e-872e86745117
-- title:
--   Neighborhood: step eq iff
-- statement:
--   **Exercise 3.21 (Scott 1981, PRG-19).** The simple criterion for identity of function-space
--   neighbourhoods: `[Y, Z] = [Y', Z']` iff both outputs are the master `Δ₂`, or the pairs coincide.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise321.lean#L166-L179
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise321.lean#L166-L179

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_69.hex_d1.Def_Scott1980_Neighborhood_Exercise321
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.step_eq_iff {Y : Set α} {Z : Set β} (hY : V₀.mem Y) (hZ : V₁.mem Z)
    {Y' : Set α} {Z' : Set β} (hY' : V₀.mem Y') (hZ' : V₁.mem Z') :
    (step Y Z : Set (ApproximableMap V₀ V₁)) = step Y' Z' ↔
      (Z = V₁.master ∧ Z' = V₁.master) ∨ (Y = Y' ∧ Z = Z') := by sorry
