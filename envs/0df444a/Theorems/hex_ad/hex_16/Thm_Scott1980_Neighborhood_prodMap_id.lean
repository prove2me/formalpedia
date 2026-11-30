-- Prove2me | Theorems.hex_ad.hex_16.Thm_Scott1980_Neighborhood_prodMap_id
-- name    : Scott1980.Neighborhood.prodMap_id
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:45:04.29307+00:00
-- url     : https://prove2.me/theorems/ad1614eb-86b0-5328-920a-ca40082eec5d
-- title:
--   Neighborhood: prod Map id
-- statement:
--   **Exercise 3.20 (Scott 1981, PRG-19).** `×` preserves identities: `I × I = I`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise319.lean#L60-L64
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise319.lean#L60-L64

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_e9.hex_26.Def_Scott1980_Neighborhood_Exercise319
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ α' β' : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}
variable {V₀' : NeighborhoodSystem α'} {V₁' : NeighborhoodSystem β'}

theorem Scott1980.Neighborhood.prodMap_id : prodMap (idMap V₀) (idMap V₁) = idMap (prod V₀ V₁) := by sorry
