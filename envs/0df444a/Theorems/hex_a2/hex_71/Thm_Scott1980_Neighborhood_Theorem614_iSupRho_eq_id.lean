-- Prove2me | Theorems.hex_a2.hex_71.Thm_Scott1980_Neighborhood_Theorem614_iSupRho_eq_id
-- name    : Scott1980.Neighborhood.Theorem614.iSupRho_eq_id
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:30:12.274271+00:00
-- url     : https://prove2.me/theorems/a2719733-f00f-56ab-8daf-2832d898136b
-- title:
--   Theorem614: i Sup Rho eq id
-- statement:
--   **`⋃ₙ ρₙ = I_𝒟`** (Scott's key identity for uniqueness). The forward inclusion uses
--   `X ⊆ z ⊆ Y ⟹ X ⊆ Y`; the reverse factors the identity step `X ⊆ X ⊆ Y` through the level
--   witnessing `X ∈ 𝒟`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem614.lean#L346-L357
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem614.lean#L346-L357

import Definitions.hex_b9.hex_48.Def_Scott1980_Neighborhood_Definition613
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_66.hex_a0.Def_Scott1980_Neighborhood_Theorem614
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise510
universe w
open Scott1980.Neighborhood.Theorem614
variable {α : Type w}

theorem Scott1980.Neighborhood.Theorem614.iSupRho_eq_id (s : Setup.{w}) : iSupRho s = idMap (colim s) := by sorry
