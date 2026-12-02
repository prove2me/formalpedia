-- Prove2me | Theorems.hex_cb.hex_1c.Thm_SquareMaximality_Multigraph_LabeledMultigraph_IsSpanningTree_ambient_connected
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.IsSpanningTree.ambient_connected
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:01:22.690552+00:00
-- url     : https://prove2.me/theorems/cb1c9fb6-a03e-5c97-8e90-3342335ef1d9
-- title:
--   Is Spanning Tree: ambient connected
-- statement:
--   The Is Spanning Tree construction uses the ambient connected property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Trees.lean#L86-L88
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Trees.lean#L86-L88

import Definitions.hex_a0.hex_7e.Def_SquareMaximality_Multigraph_Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_a2.hex_af.Def_SquareMaximality_Multigraph_Trees
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
open SquareMaximality.Multigraph.LabeledMultigraph.IsSpanningTree
variable [Fintype V] {G : LabeledMultigraph V E} {F : Finset E}

theorem SquareMaximality.Multigraph.LabeledMultigraph.IsSpanningTree.ambient_connected (hF : G.IsSpanningTree F) : G.Connected := by sorry
