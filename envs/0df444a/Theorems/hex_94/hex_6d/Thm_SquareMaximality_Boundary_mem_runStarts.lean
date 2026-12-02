-- Prove2me | Theorems.hex_94.hex_6d.Thm_SquareMaximality_Boundary_mem_runStarts
-- name    : SquareMaximality.Boundary.mem_runStarts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:08:44.715507+00:00
-- url     : https://prove2.me/theorems/946d13b8-242e-517f-bc02-88e77768aa54
-- title:
--   Boundary: mem run Starts
-- statement:
--   The Boundary construction uses the mem run Starts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Windows2D.lean#L159-L161
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Windows2D.lean#L159-L161

import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows

theorem SquareMaximality.Boundary.mem_runStarts {L a : ℕ} {B : Finset ℕ} :
    a ∈ runStarts L B ↔ a ≤ L ∧ a ∈ B ∧ (a = 0 ∨ a - 1 ∉ B) := by sorry
