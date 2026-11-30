-- Prove2me | Theorems.hex_9b.hex_a2.Thm_Scott1980_Neighborhood_bitSelect_sublist
-- name    : Scott1980.Neighborhood.bitSelect_sublist
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:08:56.009556+00:00
-- url     : https://prove2.me/theorems/9ba2b739-8c0d-50a4-882d-5d40ea1b31de
-- title:
--   Neighborhood: bit Select sublist
-- statement:
--   The Neighborhood construction uses the bit Select sublist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L329-L336
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L329-L336

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)

theorem Scott1980.Neighborhood.bitSelect_sublist (L : List ℕ) (b : ℕ) : (bitSelect L b).Sublist L := by sorry
