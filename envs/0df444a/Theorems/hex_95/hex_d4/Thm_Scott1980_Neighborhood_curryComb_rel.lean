-- Prove2me | Theorems.hex_95.hex_d4.Thm_Scott1980_Neighborhood_curryComb_rel
-- name    : Scott1980.Neighborhood.curryComb_rel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:22:46.737798+00:00
-- url     : https://prove2.me/theorems/95d443ee-c6a1-5c76-b8ff-a364ad4dffd4
-- title:
--   Neighborhood: curry Comb rel
-- statement:
--   **Exercise 7.16 — `curry` written out as a relation between neighbourhoods.** The combinator
--   relates a neighbourhood `G` of `(𝒟₀×𝒟₁→𝒟₂)` to a neighbourhood `H` of `(𝒟₀→(𝒟₁→𝒟₂))` exactly when
--   `curry g ∈ H` for every `g ∈ G`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise716.lean#L83-L103
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise716.lean#L83-L103

import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
import Definitions.hex_99.hex_a3.Def_Scott1980_Neighborhood_Exercise716
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
  {V₂ : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.curryComb_rel {G : Set (ApproximableMap (prod V₀ V₁) V₂)}
    {H : Set (ApproximableMap V₀ (funSpace V₁ V₂))} :
    (curryC V₀ V₁ V₂).rel G H ↔ (funSpace (prod V₀ V₁) V₂).mem G ∧
      (funSpace V₀ (funSpace V₁ V₂)).mem H ∧ ∀ g ∈ G, curry g ∈ H := by sorry
