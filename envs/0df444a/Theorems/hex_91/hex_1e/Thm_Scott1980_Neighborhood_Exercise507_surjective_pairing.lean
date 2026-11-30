-- Prove2me | Theorems.hex_91.hex_1e.Thm_Scott1980_Neighborhood_Exercise507_surjective_pairing
-- name    : Scott1980.Neighborhood.Exercise507.surjective_pairing
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:24:50.430141+00:00
-- url     : https://prove2.me/theorems/911e329c-a8f2-5903-b7c8-ff0ee26312fe
-- title:
--   Exercise507: surjective pairing
-- statement:
--   **Surjective pairing.** Every element `z : D₀ × D₁` is recovered from its projections:
--   `⟨p₀(z), p₁(z)⟩ = z`. This is what makes `p₀`, `p₁`, `pair` enough to encode the product.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise507.lean#L53-L55
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise507.lean#L53-L55

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_97.hex_18.Def_Scott1980_Neighborhood_Exercise507
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise507
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α β γ δ : Type*}
  {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
  {V₂ : NeighborhoodSystem γ} {V₃ : NeighborhoodSystem δ}

theorem Scott1980.Neighborhood.Exercise507.surjective_pairing (z : (prod V₀ V₁).Element) :
    pair ((proj₀ V₀ V₁).toElementMap z) ((proj₁ V₀ V₁).toElementMap z) = z := by sorry
