-- Prove2me | Theorems.hex_91.hex_d3.Thm_SquareMaximality_Multigraph_LabeledMultigraph_adjacencyMultiplicity_comm
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.adjacencyMultiplicity_comm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:01:08.182615+00:00
-- url     : https://prove2.me/theorems/91d38898-1864-5111-81ca-797bae4c4214
-- title:
--   Labeled Multigraph: adjacency Multiplicity comm
-- statement:
--   The Labeled Multigraph construction uses the adjacency Multiplicity comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Laplacian.lean#L73-L79
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Laplacian.lean#L73-L79

import Definitions.hex_a0.hex_7e.Def_SquareMaximality_Multigraph_Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_40.hex_6c.Def_SquareMaximality_Multigraph_Laplacian
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
open scoped Matrix
variable {V E : Type*} (G : LabeledMultigraph V E)
attribute [local instance] SquareMaximality.Multigraph.LabeledMultigraph.laplacianDecidableEqVertex

theorem SquareMaximality.Multigraph.LabeledMultigraph.adjacencyMultiplicity_comm [Finite E] (u v : V) :
    G.adjacencyMultiplicity u v = G.adjacencyMultiplicity v u := by sorry
