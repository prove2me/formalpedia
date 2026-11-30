-- Prove2me | Theorems.hex_a3.hex_e9.Thm_Scott1980_Neighborhood_mem_IPos
-- name    : Scott1980.Neighborhood.mem_IPos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:12:55.971556+00:00
-- url     : https://prove2.me/theorems/a3e98f77-a139-58f6-b529-85b492d48766
-- title:
--   Neighborhood: mem IPos
-- statement:
--   The Neighborhood construction uses the mem IPos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/DAtomDecidable.lean#L70-L70
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/DAtomDecidable.lean#L70-L70

import Definitions.hex_9f.hex_6d.Def_Scott1980_Neighborhood_Theorem88a
import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_da.hex_40.Def_Scott1980_Neighborhood_DAtomDecidable
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.mem_IPos {pos : List ℕ} {m : ℕ} : m ∈ IPos P pos ↔ ∀ i ∈ pos, P.X m ⊆ P.X i := by sorry
