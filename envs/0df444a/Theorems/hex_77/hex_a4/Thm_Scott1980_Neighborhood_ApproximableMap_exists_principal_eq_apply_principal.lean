-- Prove2me | Theorems.hex_77.hex_a4.Thm_Scott1980_Neighborhood_ApproximableMap_exists_principal_eq_apply_principal
-- name    : Scott1980.Neighborhood.ApproximableMap.exists_principal_eq_apply_principal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:54:34.172345+00:00
-- url     : https://prove2.me/theorems/77a4e205-9a9c-5178-8d28-7b088df47310
-- title:
--   Approximable Map: exists principal eq apply principal
-- statement:
--   **Theorem 2.7 (Scott 1981, PRG-19) — finite elements go to finite elements.** A domain
--   isomorphism `e` carries the finite (principal) element `↑X` to a finite element `↑Y` of the other
--   domain. Following Scott: with `w = e(↑X)`, the set `S = {e⁻¹(↑Y) ∣ Y ∈ w}` is directed (intersections
--   of members of `w` give upper bounds), so its union `z = ⋃ S` is an element (`sSupDirected`). One shows
--   `z = ↑X` (each `e⁻¹(↑Y) ⊑ e⁻¹(w) = ↑X`, and conversely `w ⊑ e(z)` forces `↑X = e⁻¹(w) ⊑ z`); then
--   `X ∈ z` lands in some `e⁻¹(↑Y)`, giving `w ⊑ ↑Y`, while `↑Y ⊑ w` is automatic — so `w = ↑Y`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Approximable.lean#L346-L402
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Approximable.lean#L346-L402

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic.Set
import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α β γ δ : Type*}
open Scott1980.Neighborhood.ApproximableMap
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.ApproximableMap.exists_principal_eq_apply_principal (e : V₀.Element ≃o V₁.Element)
    {X : Set α} (hX : V₀.mem X) :
    ∃ (Y : Set β) (hY : V₁.mem Y), e (V₀.principal hX) = V₁.principal hY := by sorry
