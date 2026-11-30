-- Prove2me | Theorems.hex_92.hex_84.Thm_Scott1980_Neighborhood_exists_bitSelect_lt
-- name    : Scott1980.Neighborhood.exists_bitSelect_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:08:59.869576+00:00
-- url     : https://prove2.me/theorems/9284f46c-e478-57d9-a016-919dec8e4115
-- title:
--   Neighborhood: exists bit Select lt
-- statement:
--   The Neighborhood construction uses the exists bit Select lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L338-L353
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L338-L353

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)

theorem Scott1980.Neighborhood.exists_bitSelect_lt {L sub : List ℕ} (hsub : sub.Sublist L) :
    ∃ b, b < 2 ^ L.length ∧ bitSelect L b = sub := by sorry
