-- Prove2me | Theorems.hex_9b.hex_77.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_isLink
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_isLink
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:58:29.991987+00:00
-- url     : https://prove2.me/theorems/9b770f28-405e-50ab-8a65-c0cad7f876cc
-- title:
--   Labeled Multigraph: delete Loops is Link
-- statement:
--   The Labeled Multigraph construction uses the delete Loops is Link property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Basic.lean#L81-L83
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Basic.lean#L81-L83

import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_a0.hex_7e.Def_SquareMaximality_Multigraph_Basic
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
variable {e : E} {u v : V}

theorem SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_isLink (e : G.NonLoopEdge) (u v : V) :
    G.deleteLoops.IsLink e u v ↔ G.IsLink e.1 u v := by sorry
