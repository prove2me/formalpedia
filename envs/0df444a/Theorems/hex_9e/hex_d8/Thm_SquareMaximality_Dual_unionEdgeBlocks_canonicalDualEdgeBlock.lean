-- Prove2me | Theorems.hex_9e.hex_d8.Thm_SquareMaximality_Dual_unionEdgeBlocks_canonicalDualEdgeBlock
-- name    : SquareMaximality.Dual.unionEdgeBlocks_canonicalDualEdgeBlock
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:30:17.763708+00:00
-- url     : https://prove2.me/theorems/9ed819a8-c6ed-5337-a64f-0ba5ad4f5df8
-- title:
--   Dual: union Edge Blocks canonical Dual Edge Block
-- statement:
--   Taking the union of all canonical blocks recovers precisely the dual
--   labels incident with at least one vacancy.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Components.lean#L215-L243
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Components.lean#L215-L243

import Definitions.hex_2e.hex_82.Def_SquareMaximality_Dual_Encoding
import Definitions.hex_4a.hex_a5.Def_SquareMaximality_Boundary_Canonical
import Definitions.hex_cd.hex_27.Def_SquareMaximality_Multigraph_Events
import Definitions.hex_fc.hex_dc.Def_SquareMaximality_Dual_Components
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph

theorem SquareMaximality.Dual.unionEdgeBlocks_canonicalDualEdgeBlock (R S : ℕ) (A : Finset Point) :
    Multigraph.LabeledMultigraph.unionEdgeBlocks (canonicalDualEdgeBlock R S A) =
      vacancyDualEdges (encodedPrimalVacancies R S A) := by sorry
