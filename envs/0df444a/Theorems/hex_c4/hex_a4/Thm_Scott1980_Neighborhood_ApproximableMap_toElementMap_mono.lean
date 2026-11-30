-- Prove2me | Theorems.hex_c4.hex_a4.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_mono
-- name    : Scott1980.Neighborhood.ApproximableMap.toElementMap_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:34:34.240333+00:00
-- url     : https://prove2.me/theorems/c4a464c0-5f4b-5b93-85c4-8dc54f01dc5d
-- title:
--   Approximable Map: to Element Map mono
-- statement:
--   **Proposition 2.2(iii) (Scott 1981, PRG-19).** Approximable maps are monotone on elements:
--   `x ⊑ y ⟹ f(x) ⊑ f(y)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Approximable.lean#L160-L163
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Approximable.lean#L160-L163

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic.Set
import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α β γ δ : Type*}
open Scott1980.Neighborhood.ApproximableMap
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.ApproximableMap.toElementMap_mono (f : ApproximableMap V₀ V₁) {x y : V₀.Element} (hxy : x ≤ y) :
    f.toElementMap x ≤ f.toElementMap y := by sorry
