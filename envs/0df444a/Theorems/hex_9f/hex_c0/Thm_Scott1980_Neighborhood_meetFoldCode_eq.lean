-- Prove2me | Theorems.hex_9f.hex_c0.Thm_Scott1980_Neighborhood_meetFoldCode_eq
-- name    : Scott1980.Neighborhood.meetFoldCode_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:13:14.400297+00:00
-- url     : https://prove2.me/theorems/9fc0df13-8442-5f7f-a8a9-f33fe57b4de5
-- title:
--   Neighborhood: meet Fold Code eq
-- statement:
--   The Neighborhood construction uses the meet Fold Code eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/DAtomDecidable.lean#L266-L273
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/DAtomDecidable.lean#L266-L273

import Definitions.hex_9f.hex_6d.Def_Scott1980_Neighborhood_Theorem88a
import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_da.hex_40.Def_Scott1980_Neighborhood_DAtomDecidable
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable (cons : ℕ → ℕ)

theorem Scott1980.Neighborhood.meetFoldCode_eq (c : ℕ) : meetFoldCode P cons c = meetFold P cons (decodeList c) := by sorry
