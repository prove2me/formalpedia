-- Prove2me | Theorems.hex_61.hex_65.Thm_Scott1980_Neighborhood_step_eq_of_ne_master
-- name    : Scott1980.Neighborhood.step_eq_of_ne_master
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:40:36.61814+00:00
-- url     : https://prove2.me/theorems/61656888-540d-40f5-b830-6ccc58af8d2e
-- title:
--   Neighborhood: step eq of ne master
-- statement:
--   **Exercise 3.21 (Scott 1981, PRG-19).** If `Z ≠ Δ₂`, the neighbourhood `[Y, Z]` determines both
--   endpoints: `[Y, Z] = [Y', Z']` implies `Y = Y'` and `Z = Z'`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise321.lean#L130-L160
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise321.lean#L130-L160

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_69.hex_d1.Def_Scott1980_Neighborhood_Exercise321
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.step_eq_of_ne_master {Y : Set α} {Z : Set β} (hY : V₀.mem Y) (hZ : V₁.mem Z)
    {Y' : Set α} {Z' : Set β} (hY' : V₀.mem Y') (hZ' : V₁.mem Z') (hZne : Z ≠ V₁.master)
    (h : (step Y Z : Set (ApproximableMap V₀ V₁)) = step Y' Z') : Y = Y' ∧ Z = Z' := by sorry
