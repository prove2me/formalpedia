-- Prove2me | Theorems.hex_83.hex_98.Thm_SquareMaximality_Multigraph_LabeledMultigraph_adjacencyMatrix_diagonal
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.adjacencyMatrix_diagonal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:00:58.359241+00:00
-- url     : https://prove2.me/theorems/83984141-efab-52b0-a6b5-90d832761d5e
-- title:
--   Labeled Multigraph: adjacency Matrix diagonal
-- statement:
--   The Labeled Multigraph construction uses the adjacency Matrix diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Laplacian.lean#L121-L122
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Laplacian.lean#L121-L122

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

theorem SquareMaximality.Multigraph.LabeledMultigraph.adjacencyMatrix_diagonal [Finite E] (u : V) : G.adjacencyMatrix u u = 0 := by sorry
