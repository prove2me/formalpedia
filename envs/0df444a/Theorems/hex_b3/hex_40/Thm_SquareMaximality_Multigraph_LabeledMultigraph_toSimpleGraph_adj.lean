-- Prove2me | Theorems.hex_b3.hex_40.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toSimpleGraph_adj
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.toSimpleGraph_adj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:58:49.117297+00:00
-- url     : https://prove2.me/theorems/b340ee2d-4de6-5c0b-8d8e-e9533381cce3
-- title:
--   Labeled Multigraph: to Simple Graph adj
-- statement:
--   The Labeled Multigraph construction uses the to Simple Graph adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Basic.lean#L143-L145
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Basic.lean#L143-L145

import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_a0.hex_7e.Def_SquareMaximality_Multigraph_Basic
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
variable {e : E} {u v : V}

theorem SquareMaximality.Multigraph.LabeledMultigraph.toSimpleGraph_adj (u v : V) :
    G.toSimpleGraph.Adj u v ↔ u ≠ v ∧ ∃ e, G.IsLink e u v := by sorry
