-- Prove2me | Theorems.hex_ba.hex_ee.Thm_Scott1980_Neighborhood_primrec_funImpChar
-- name    : Scott1980.Neighborhood.primrec_funImpChar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:11:46.251513+00:00
-- url     : https://prove2.me/theorems/baee2ae7-e17b-5447-b5bb-872525745c12
-- title:
--   Neighborhood: primrec fun Imp Char
-- statement:
--   The Neighborhood construction uses the primrec fun Imp Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L986-L989
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L986-L989

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)

theorem Scott1980.Neighborhood.primrec_funImpChar (fc0 fc1 : ℕ → ℕ) (hfc0p : Nat.Primrec fc0) (hfc1p : Nat.Primrec fc1) :
    Nat.Primrec (funImpChar P₀ P₁ fc0 fc1) := by sorry
