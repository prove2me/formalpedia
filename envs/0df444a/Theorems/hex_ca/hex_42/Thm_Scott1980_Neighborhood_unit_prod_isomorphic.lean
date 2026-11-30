-- Prove2me | Theorems.hex_ca.hex_42.Thm_Scott1980_Neighborhood_unit_prod_isomorphic
-- name    : Scott1980.Neighborhood.unit_prod_isomorphic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:02:19.619477+00:00
-- url     : https://prove2.me/theorems/ca422f47-fbb6-5e6a-a993-6a7c1bf95981
-- title:
--   Neighborhood: unit prod isomorphic
-- statement:
--   The Neighborhood construction uses the unit prod isomorphic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise315.lean#L141-L141
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise315.lean#L141-L141

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α β γ α' β' : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}
variable {V₀' : NeighborhoodSystem α'} {V₁' : NeighborhoodSystem β'}

theorem Scott1980.Neighborhood.unit_prod_isomorphic : prod unitSys V₀ ≅ᴰ V₀ := by sorry
