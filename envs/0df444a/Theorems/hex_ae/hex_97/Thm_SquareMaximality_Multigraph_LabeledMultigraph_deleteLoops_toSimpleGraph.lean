-- Prove2me | Theorems.hex_ae.hex_97.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_toSimpleGraph
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_toSimpleGraph
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:58:48.423525+00:00
-- url     : https://prove2.me/theorems/ae9780b6-690c-579c-b4f4-dd3b892365a0
-- title:
--   Labeled Multigraph: delete Loops to Simple Graph
-- statement:
--   Loop deletion does not change the underlying simple graph.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Basic.lean#L153-L159
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Basic.lean#L153-L159

import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_a0.hex_7e.Def_SquareMaximality_Multigraph_Basic
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
variable {e : E} {u v : V}

theorem SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_toSimpleGraph : G.deleteLoops.toSimpleGraph = G.toSimpleGraph := by sorry
