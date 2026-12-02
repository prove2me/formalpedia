-- Prove2me | Theorems.hex_cd.hex_ec.Thm_SquareMaximality_Dual_mem_toPrimalVertices
-- name    : SquareMaximality.Dual.mem_toPrimalVertices
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:23:38.304876+00:00
-- url     : https://prove2.me/theorems/cdecf8d2-086e-5d12-b459-bd2549eacb49
-- title:
--   Dual: mem to Primal Vertices
-- statement:
--   The Dual construction uses the mem to Primal Vertices property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Encoding.lean#L50-L66
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Encoding.lean#L50-L66

import Definitions.hex_3a.hex_9a.Def_SquareMaximality_Dual_Vacancies
import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Definitions.hex_2e.hex_82.Def_SquareMaximality_Dual_Encoding
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual

theorem SquareMaximality.Dual.mem_toPrimalVertices
    {R S : ℕ} {V : Finset Boundary.LatticePoint}
    (hV : V ⊆ Boundary.grid R S)
    {p : Fin (R + 1) × Fin (S + 1)} :
    p ∈ toPrimalVertices R S V hV ↔ finPoint p ∈ V := by sorry
