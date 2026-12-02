-- Prove2me | Theorems.hex_a4.hex_33.Thm_SquareMaximality_Multigraph_LabeledMultigraph_sum_containmentRatio_le_one
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.sum_containmentRatio_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:27:09.753913+00:00
-- url     : https://prove2.me/theorems/a43302b5-1b68-5771-ba90-59b359ed2d9a
-- title:
--   Labeled Multigraph: sum containment Ratio le one
-- statement:
--   Under the uniform spanning-tree measure, probabilities of pairwise
--   incompatible containment events sum to at most one.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Incompatible.lean#L67-L78
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Incompatible.lean#L67-L78

import Definitions.hex_cd.hex_27.Def_SquareMaximality_Multigraph_Events
import Mathlib.Algebra.BigOperators.Field
import Definitions.hex_b7.hex_1f.Def_SquareMaximality_Multigraph_Incompatible
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E ι : Type*} (G : LabeledMultigraph V E)
variable [Fintype V] [Fintype E] [Fintype ι]
attribute [local instance] SquareMaximality.Multigraph.LabeledMultigraph.incompatibleDecidableEqEdge

theorem SquareMaximality.Multigraph.LabeledMultigraph.sum_containmentRatio_le_one
    (hG : 0 < G.spanningTreeCount)
    {F : ι → Finset E} (hF : G.PairwiseIncompatible F) :
    ∑ i, G.containmentRatio (F i) ≤ 1 := by sorry
