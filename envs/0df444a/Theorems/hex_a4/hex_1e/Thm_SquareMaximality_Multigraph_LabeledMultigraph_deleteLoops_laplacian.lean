-- Prove2me | Theorems.hex_a4.hex_1e.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_laplacian
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_laplacian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:01:11.413282+00:00
-- url     : https://prove2.me/theorems/a41ee23b-f304-5d8a-8901-3cd5048257c2
-- title:
--   Labeled Multigraph: delete Loops laplacian
-- statement:
--   The Labeled Multigraph construction uses the delete Loops laplacian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Laplacian.lean#L189-L195
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Laplacian.lean#L189-L195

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

theorem SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_laplacian (R : Type*) [CommRing R] [Fintype V] [Finite E] :
    G.deleteLoops.laplacian R = G.laplacian R := by sorry
