-- Prove2me | Theorems.hex_53.hex_7f.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_iSupDirected
-- name    : Scott1980.Neighborhood.ApproximableMap.toElementMap_iSupDirected
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:58:02.158035+00:00
-- url     : https://prove2.me/theorems/537f430e-3a4b-56dd-b983-6cf136292cb4
-- title:
--   Approximable Map: to Element Map i Sup Directed
-- statement:
--   **Exercise 2.11 (Scott 1981, PRG-19).** Approximable mappings *preserve directed unions*:
--   `f(⋃ᵢ a i) = ⋃ᵢ f(a i)`. Both sides have member `Y` iff `∃ i X, X ∈ a i ∧ X f Y`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/ApproximableExercises.lean#L176-L191
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/ApproximableExercises.lean#L176-L191

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Mathlib.Data.Set.Image
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Theorems.hex_c4.hex_a4.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_mono

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α β γ : Type*}
open Scott1980.Neighborhood.ApproximableMap
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.ApproximableMap.toElementMap_iSupDirected (f : ApproximableMap V₀ V₁) {I : Type*} [Nonempty I]
    (a : I → V₀.Element) (hdir : ∀ i j, ∃ k, a i ≤ a k ∧ a j ≤ a k) :
    f.toElementMap (NeighborhoodSystem.iSupDirected a hdir) =
      NeighborhoodSystem.iSupDirected (fun i => f.toElementMap (a i))
        (fun i j => by
          obtain ⟨k, hik, hjk⟩ := hdir i j
          exact ⟨k, f.toElementMap_mono hik, f.toElementMap_mono hjk⟩) := by sorry
