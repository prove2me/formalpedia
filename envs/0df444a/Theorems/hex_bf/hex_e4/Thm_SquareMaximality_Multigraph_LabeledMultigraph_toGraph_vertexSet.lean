-- Prove2me | Theorems.hex_bf.hex_e4.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_vertexSet
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.toGraph_vertexSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:58:38.381984+00:00
-- url     : https://prove2.me/theorems/bfe43198-b81e-5ffc-b0f6-0ca6993cfe78
-- title:
--   Labeled Multigraph: to Graph vertex Set
-- statement:
--   The Labeled Multigraph construction uses the to Graph vertex Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Basic.lean#L115-L116
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Basic.lean#L115-L116

import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_a0.hex_7e.Def_SquareMaximality_Multigraph_Basic
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
variable {e : E} {u v : V}

theorem SquareMaximality.Multigraph.LabeledMultigraph.toGraph_vertexSet : G.toGraph.vertexSet = Set.univ := by sorry

attribute [defeq] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_vertexSet
