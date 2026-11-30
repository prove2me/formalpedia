-- Prove2me | Theorems.hex_50.hex_2d.Thm_Scott1980_Neighborhood_selectFn_one_iff_imp
-- name    : Scott1980.Neighborhood.selectFn_one_iff_imp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:11:44.866942+00:00
-- url     : https://prove2.me/theorems/502d7f5b-2fee-57a1-8b3d-2768f47a9e83
-- title:
--   Neighborhood: select Fn one iff imp
-- statement:
--   `selectFn A B 1 = 1` decides the implication `A = 1 → B = 1` for `A ∈ {0,1}`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L955-L959
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L955-L959

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)

theorem Scott1980.Neighborhood.selectFn_one_iff_imp {A B : ℕ} (hA : A ≤ 1) :
    selectFn A B 1 = 1 ↔ (A = 1 → B = 1) := by sorry
