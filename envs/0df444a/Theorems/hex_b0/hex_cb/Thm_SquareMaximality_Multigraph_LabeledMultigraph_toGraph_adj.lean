-- Prove2me | Theorems.hex_b0.hex_cb.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_adj
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.toGraph_adj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:58:41.931036+00:00
-- url     : https://prove2.me/theorems/b0cb7cd8-698a-5f38-84ae-10f3d2832d51
-- title:
--   Labeled Multigraph: to Graph adj
-- statement:
--   The Labeled Multigraph construction uses the to Graph adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Basic.lean#L127-L128
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Basic.lean#L127-L128

import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_a0.hex_7e.Def_SquareMaximality_Multigraph_Basic
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
variable {e : E} {u v : V}

theorem SquareMaximality.Multigraph.LabeledMultigraph.toGraph_adj (u v : V) : G.toGraph.Adj u v ↔ ∃ e, G.IsLink e u v := by sorry
