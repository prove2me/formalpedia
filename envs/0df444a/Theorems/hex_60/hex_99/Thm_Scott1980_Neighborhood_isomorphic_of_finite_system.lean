-- Prove2me | Theorems.hex_60.hex_99.Thm_Scott1980_Neighborhood_isomorphic_of_finite_system
-- name    : Scott1980.Neighborhood.isomorphic_of_finite_system
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:15:07.52135+00:00
-- url     : https://prove2.me/theorems/6099c3b2-584a-5d7b-a51a-ddb8b9e2aad5
-- title:
--   Neighborhood: isomorphic of finite system
-- statement:
--   **Exercise 6.28 (Scott 1981, PRG-19; suggested by G. Plotkin).** If `𝒟` and `ℰ` are *finite*
--   neighbourhood systems with `𝒟 ⊴ ℰ` and `ℰ ⊴ 𝒟`, then `𝒟 ≅ ℰ`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise628.lean#L140-L144
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise628.lean#L140-L144

import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_82.hex_d6.Def_Scott1980_Neighborhood_Proposition612
import Definitions.hex_80.hex_b0.Def_Scott1980_Neighborhood_Exercise628
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.isomorphic_of_finite_system (hD : D.IsFinite) (hE : E.IsFinite)
    (h₁ : D ⊴ E) (h₂ : E ⊴ D) : D ≅ᴰ E := by sorry
