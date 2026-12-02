-- Prove2me | Theorems.hex_95.hex_01.Thm_SquareMaximality_Dual_dualEdgeGraph_adj_iff
-- name    : SquareMaximality.Dual.dualEdgeGraph_adj_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:22:28.689697+00:00
-- url     : https://prove2.me/theorems/9501f5d6-6762-56f9-983f-bb53083950fb
-- title:
--   Dual: dual Edge Graph adj iff
-- statement:
--   The Dual construction uses the dual Edge Graph adj iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Vacancies.lean#L175-L180
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Vacancies.lean#L175-L180

import Definitions.hex_59.hex_15.Def_SquareMaximality_Dual_Rectangle
import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
import Definitions.hex_3a.hex_9a.Def_SquareMaximality_Dual_Vacancies
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph

theorem SquareMaximality.Dual.dualEdgeGraph_adj_iff
    {r s : ℕ} {X : Finset (Fin r × Fin s)}
    (u v : RectangleDualVertex r s) :
    (dualEdgeGraph X).Adj u v ↔
      u ≠ v ∧ ∃ e ∈ vacancyDualEdges X, (rectangleDual r s).IsLink e u v := by sorry
