-- Prove2me | Theorems.hex_70.hex_63.Thm_SquareMaximality_Multigraph_LabeledMultigraph_laplacian_row_sum
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.laplacian_row_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:03:06.412849+00:00
-- url     : https://prove2.me/theorems/70631b22-3dfd-5299-8afe-f876f39fc00a
-- title:
--   Labeled Multigraph: laplacian row sum
-- statement:
--   Every row of the Laplacian sums to zero.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Laplacian.lean#L173-L177
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Laplacian.lean#L173-L177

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

theorem SquareMaximality.Multigraph.LabeledMultigraph.laplacian_row_sum (R : Type*) [CommRing R] [Fintype V] [Finite E] (u : V) :
    ∑ v, G.laplacian R u v = 0 := by sorry
