-- Prove2me | Theorems.hex_ae.hex_02.Thm_Scott1980_Neighborhood_funSpace_congr_right
-- name    : Scott1980.Neighborhood.funSpace_congr_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:48:11.568576+00:00
-- url     : https://prove2.me/theorems/ae02d5fa-5eeb-5c8e-8ee6-b0c5dbe4d07e
-- title:
--   Neighborhood: fun Space congr right
-- statement:
--   **`funSpace` congruence, codomain slot.** `𝒟₁ ≅ᴰ 𝒟₁'` `⟹` `(𝒟₀ → 𝒟₁) ≅ᴰ (𝒟₀ → 𝒟₁')`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise825Congr.lean#L110-L111
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise825Congr.lean#L110-L111

import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_ca.hex_8b.Def_Scott1980_Neighborhood_Exercise324
import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
import Definitions.hex_b8.hex_86.Def_Scott1980_Neighborhood_Exercise825Congr
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ α' β' : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable {V₀' : NeighborhoodSystem α'} {V₁' : NeighborhoodSystem β'}

theorem Scott1980.Neighborhood.funSpace_congr_right (h1 : V₁ ≅ᴰ V₁') : funSpace V₀ V₁ ≅ᴰ funSpace V₀ V₁' := by sorry
