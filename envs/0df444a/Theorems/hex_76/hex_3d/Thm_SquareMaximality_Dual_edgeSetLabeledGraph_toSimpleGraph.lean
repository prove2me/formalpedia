-- Prove2me | Theorems.hex_76.hex_3d.Thm_SquareMaximality_Dual_edgeSetLabeledGraph_toSimpleGraph
-- name    : SquareMaximality.Dual.edgeSetLabeledGraph_toSimpleGraph
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:56:36.396542+00:00
-- url     : https://prove2.me/theorems/763df580-b333-57d9-9537-ec1c74e6f577
-- title:
--   Dual: edge Set Labeled Graph to Simple Graph
-- statement:
--   The Dual construction uses the edge Set Labeled Graph to Simple Graph property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/PlanarComplement.lean#L5005-L5018
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/PlanarComplement.lean#L5005-L5018

import Definitions.hex_ff.hex_15.Def_SquareMaximality_Dual_BoundaryDeterminants
import Definitions.hex_b2.hex_69.Def_SquareMaximality_Multigraph_ContractionTrees
import Definitions.hex_33.hex_d7.Def_SquareMaximality_Boundary_Euler
import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
open Multigraph.LabeledMultigraph
noncomputable section
attribute [local instance] SquareMaximality.Dual.planarComplementContractedVertexFintype

theorem SquareMaximality.Dual.edgeSetLabeledGraph_toSimpleGraph
    {V : Type*} (G : SimpleGraph V) :
    (edgeSetLabeledGraph G).toSimpleGraph = G := by sorry
