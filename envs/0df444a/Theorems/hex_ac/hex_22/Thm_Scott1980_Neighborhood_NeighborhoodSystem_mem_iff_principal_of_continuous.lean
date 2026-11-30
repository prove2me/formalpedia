-- Prove2me | Theorems.hex_ac.hex_22.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_iff_principal_of_continuous
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.mem_iff_principal_of_continuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:23:42.5373+00:00
-- url     : https://prove2.me/theorems/ac22a787-3d89-5b4b-8323-39188a90166e
-- title:
--   Neighborhood System: mem iff principal of continuous
-- statement:
--   **Exercise 2.13 — Scott's union formula for a continuous map.** For continuous `c` and any
--   `x ∈ |𝒟₀|`: `Y ∈ c(x) ↔ ∃ X ∈ x, Y ∈ c(↑X)`.
--
--   * `→` : `c⁻¹[[Y]]` is open and contains `x`, so it contains a basic neighbourhood `[X]` with `X ∈ x`;
--     since `↑X ∈ [X]`, `Y ∈ c(↑X)`.
--   * `←` : `↑X ⊑ x` and `c` monotone (`continuous_monotone`) give `c(↑X) ⊑ c(x)`, transporting `Y`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise213.lean#L82-L94
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise213.lean#L82-L94

import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_16.hex_43.Def_Scott1980_Neighborhood_Exercise122
import Definitions.hex_d3.hex_d2.Def_Scott1980_Neighborhood_Exercise213
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
universe u
variable {α : Type u} {β : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
open Scott1980.Neighborhood.NeighborhoodSystem

theorem Scott1980.Neighborhood.NeighborhoodSystem.mem_iff_principal_of_continuous {c : V₀.Element → V₁.Element} (hc : Continuous c)
    (x : V₀.Element) {Y : Set β} :
    (c x).mem Y ↔ ∃ (X : Set α) (hx : x.mem X), (c (V₀.principal (x.sub hx))).mem Y := by sorry
