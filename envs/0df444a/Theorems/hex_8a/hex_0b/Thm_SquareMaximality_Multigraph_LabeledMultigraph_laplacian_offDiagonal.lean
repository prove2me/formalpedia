-- Prove2me | Theorems.hex_8a.hex_0b.Thm_SquareMaximality_Multigraph_LabeledMultigraph_laplacian_offDiagonal
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.laplacian_offDiagonal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:01:33.227151+00:00
-- url     : https://prove2.me/theorems/8a0b0ee5-c615-509e-9fd9-a8389a275c76
-- title:
--   Labeled Multigraph: laplacian off Diagonal
-- statement:
--   The Labeled Multigraph construction uses the laplacian off Diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Laplacian.lean#L158-L161
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Laplacian.lean#L158-L161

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

theorem SquareMaximality.Multigraph.LabeledMultigraph.laplacian_offDiagonal (R : Type*) [CommRing R] [Fintype V] [Finite E]
    {u v : V} (h : u ≠ v) :
    G.laplacian R u v = -(G.adjacencyMultiplicity u v : R) := by sorry
