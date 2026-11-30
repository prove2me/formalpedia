-- Prove2me | Theorems.hex_64.hex_d5.Thm_Scott1980_Neighborhood_interFrom_eq_of_foldl
-- name    : Scott1980.Neighborhood.interFrom_eq_of_foldl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:11:11.771802+00:00
-- url     : https://prove2.me/theorems/64d535ed-9c85-5cde-8fcb-da544d872c3d
-- title:
--   Neighborhood: inter From eq of foldl
-- statement:
--   The fold of `inter` along `js` (starting from `a`, with `X a = A`) computes the running
--   intersection `interFrom A js` — *provided* that intersection is consistent (so each prefix is too, by
--   `inter_spec`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L268-L281
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L268-L281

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

theorem Scott1980.Neighborhood.interFrom_eq_of_foldl : ∀ (js : List ℕ) (A : Set α) (a : ℕ),
    P.X a = A → V.mem A → V.mem (interFrom P A js) →
    P.X (js.foldl (fun acc j => P.inter acc j) a) = interFrom P A js
  := by sorry
