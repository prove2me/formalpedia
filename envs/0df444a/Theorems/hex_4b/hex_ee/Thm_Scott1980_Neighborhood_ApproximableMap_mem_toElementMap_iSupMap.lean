-- Prove2me | Theorems.hex_4b.hex_ee.Thm_Scott1980_Neighborhood_ApproximableMap_mem_toElementMap_iSupMap
-- name    : Scott1980.Neighborhood.ApproximableMap.mem_toElementMap_iSupMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:18:24.508755+00:00
-- url     : https://prove2.me/theorems/4beea2f5-45e4-40cb-8cd7-797c133bb146
-- title:
--   Approximable Map: mem to Element Map i Sup Map
-- statement:
--   **Exercise 2.12.** The induced elementwise map is the pointwise union: `g(x) = ⋃ᵢ f i (x)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/ApproximableExercises.lean#L214-L222
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/ApproximableExercises.lean#L214-L222

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Mathlib.Data.Set.Image
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α β γ : Type*}
open Scott1980.Neighborhood.ApproximableMap
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.ApproximableMap.mem_toElementMap_iSupMap {I : Type*} [Nonempty I] (f : I → ApproximableMap V₀ V₁)
    (hdir : ∀ i j, ∃ k, (∀ X Y, (f i).rel X Y → (f k).rel X Y) ∧
      (∀ X Y, (f j).rel X Y → (f k).rel X Y)) (x : V₀.Element) {Y : Set β} :
    ((iSupMap f hdir).toElementMap x).mem Y ↔ ∃ i, ((f i).toElementMap x).mem Y := by sorry
