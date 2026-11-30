-- Prove2me | Theorems.hex_68.hex_fc.Thm_Scott1980_Neighborhood_idxchain_spec
-- name    : Scott1980.Neighborhood.idxchain_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:08:50.114144+00:00
-- url     : https://prove2.me/theorems/68fcebfd-0b40-5e2e-b267-10c5387f283a
-- title:
--   Neighborhood: idxchain spec
-- statement:
--   When `js` is consistent, the `inter`-chain index genuinely indexes `⋂{X_j ∣ j ∈ js}`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L287-L289
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L287-L289

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)
variable {V : NeighborhoodSystem α} (P : ComputablePresentation V)

theorem Scott1980.Neighborhood.idxchain_spec {js : List ℕ} (h : V.mem (interFrom P V.master js)) :
    P.X (idxchain P js) = interFrom P V.master js := by sorry
