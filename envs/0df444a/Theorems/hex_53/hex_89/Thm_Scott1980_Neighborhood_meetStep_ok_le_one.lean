-- Prove2me | Theorems.hex_53.hex_89.Thm_Scott1980_Neighborhood_meetStep_ok_le_one
-- name    : Scott1980.Neighborhood.meetStep_ok_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:13:00.366888+00:00
-- url     : https://prove2.me/theorems/5389fc58-a3ad-56b7-98b8-ac7963fdaa70
-- title:
--   Neighborhood: meet Step ok le one
-- statement:
--   The Neighborhood construction uses the meet Step ok le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/DAtomDecidable.lean#L115-L125
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/DAtomDecidable.lean#L115-L125

import Definitions.hex_9f.hex_6d.Def_Scott1980_Neighborhood_Theorem88a
import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_da.hex_40.Def_Scott1980_Neighborhood_DAtomDecidable
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable (cons : ℕ → ℕ)

theorem Scott1980.Neighborhood.meetStep_ok_le_one (r i : ℕ) : (meetStep P cons r i).unpair.1 ≤ 1 := by sorry
