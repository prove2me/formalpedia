-- Prove2me | Theorems.hex_93.hex_81.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_ofMono_principal
-- name    : Scott1980.Neighborhood.ApproximableMap.toElementMap_ofMono_principal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:20:24.532065+00:00
-- url     : https://prove2.me/theorems/9381c12c-ee37-53b2-a5b0-b307f6158262
-- title:
--   Approximable Map: to Element Map of Mono principal
-- statement:
--   **Exercise 2.8 (extension, computed).** The map `ofMono m` realizes `m` on finite elements:
--   `(ofMono m)(↑X) = m(↑X)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/ApproximableExercises.lean#L115-L127
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/ApproximableExercises.lean#L115-L127

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Mathlib.Data.Set.Image
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α β γ : Type*}
open Scott1980.Neighborhood.ApproximableMap
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.ApproximableMap.toElementMap_ofMono_principal
    (m : (X : Set α) → V₀.mem X → V₁.Element)
    (hmono : ∀ (X X' : Set α) (hX : V₀.mem X) (hX' : V₀.mem X'), X' ⊆ X → m X hX ≤ m X' hX')
    (X : Set α) (hX : V₀.mem X) :
    (ofMono m hmono).toElementMap (V₀.principal hX) = m X hX := by sorry
