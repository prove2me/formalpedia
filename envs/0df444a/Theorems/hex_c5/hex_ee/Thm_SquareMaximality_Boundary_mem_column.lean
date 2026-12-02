-- Prove2me | Theorems.hex_c5.hex_ee.Thm_SquareMaximality_Boundary_mem_column
-- name    : SquareMaximality.Boundary.mem_column
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:08:43.594052+00:00
-- url     : https://prove2.me/theorems/c5eec477-4b34-53f3-9bb6-7e53fc52be37
-- title:
--   Boundary: mem column
-- statement:
--   The Boundary construction uses the mem column property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Windows2D.lean#L46-L48
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Windows2D.lean#L46-L48

import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows

theorem SquareMaximality.Boundary.mem_column {S : ℕ} {V : Finset LatticePoint} {x y : ℕ} :
    y ∈ column S V x ↔ y ≤ S ∧ (x, y) ∈ V := by sorry
