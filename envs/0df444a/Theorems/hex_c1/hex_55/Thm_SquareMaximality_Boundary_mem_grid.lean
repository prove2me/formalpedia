-- Prove2me | Theorems.hex_c1.hex_55.Thm_SquareMaximality_Boundary_mem_grid
-- name    : SquareMaximality.Boundary.mem_grid
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:08:43.644439+00:00
-- url     : https://prove2.me/theorems/c1558a77-8417-52bd-8bd0-a6acb806116d
-- title:
--   Boundary: mem grid
-- statement:
--   The Boundary construction uses the mem grid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Windows2D.lean#L38-L40
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Windows2D.lean#L38-L40

import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows

theorem SquareMaximality.Boundary.mem_grid {R S : ℕ} {z : LatticePoint} :
    z ∈ grid R S ↔ z.1 ≤ R ∧ z.2 ≤ S := by sorry
