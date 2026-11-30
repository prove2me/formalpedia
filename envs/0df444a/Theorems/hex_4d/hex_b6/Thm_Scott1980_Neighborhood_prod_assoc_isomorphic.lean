-- Prove2me | Theorems.hex_4d.hex_b6.Thm_Scott1980_Neighborhood_prod_assoc_isomorphic
-- name    : Scott1980.Neighborhood.prod_assoc_isomorphic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:02:00.621329+00:00
-- url     : https://prove2.me/theorems/4db6f5ef-f5b4-5669-9761-786dd51bc2bc
-- title:
--   Neighborhood: prod assoc isomorphic
-- statement:
--   **Exercise 3.15(ii).** `𝒟₀ × (𝒟₁ × 𝒟₂) ≅ (𝒟₀ × 𝒟₁) × 𝒟₂`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise315.lean#L101-L102
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise315.lean#L101-L102

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α β γ α' β' : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}
variable {V₀' : NeighborhoodSystem α'} {V₁' : NeighborhoodSystem β'}

theorem Scott1980.Neighborhood.prod_assoc_isomorphic : prod V₀ (prod V₁ V₂) ≅ᴰ prod (prod V₀ V₁) V₂ := by sorry
