-- Prove2me | Theorems.hex_6a.hex_4e.Thm_SquareMaximality_Multigraph_LabeledMultigraph_laplacian_apply_eq_diagonal_sub
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.laplacian_apply_eq_diagonal_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:01:34.937706+00:00
-- url     : https://prove2.me/theorems/6a4efe83-a4fd-5a87-88a0-fffa7729fbc9
-- title:
--   Labeled Multigraph: laplacian apply eq diagonal sub
-- statement:
--   The Labeled Multigraph construction uses the laplacian apply eq diagonal sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Laplacian.lean#L163-L170
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Laplacian.lean#L163-L170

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

theorem SquareMaximality.Multigraph.LabeledMultigraph.laplacian_apply_eq_diagonal_sub (R : Type*) [CommRing R] [Fintype V] [Finite E]
    (u v : V) :
    G.laplacian R u v =
      (if u = v then (G.degree u : R) else 0) - (G.adjacencyMultiplicity u v : R) := by sorry
