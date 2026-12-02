-- Prove2me | Theorems.hex_96.hex_66.Thm_SquareMaximality_Boundary_mem_internalRunStarts_iff_runStart_not_marked
-- name    : SquareMaximality.Boundary.mem_internalRunStarts_iff_runStart_not_marked
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:09:13.184233+00:00
-- url     : https://prove2.me/theorems/966616d5-6dbb-5556-abd3-7c79167c1df5
-- title:
--   Boundary: mem internal Run Starts iff run Start not marked
-- statement:
--   The Boundary construction uses the mem internal Run Starts iff run Start not marked property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Windows2D.lean#L167-L194
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Windows2D.lean#L167-L194

import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows

theorem SquareMaximality.Boundary.mem_internalRunStarts_iff_runStart_not_marked {L a : ℕ} {B : Finset ℕ} :
    a ∈ internalRunStarts L B ↔ a ∈ runStarts L B ∧ ¬ runMarked L B a := by sorry
