-- Prove2me | Theorems.hex_ba.hex_bb.Thm_SquareMaximality_Multigraph_LabeledMultigraph_laplacian_apply
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.laplacian_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:01:02.800305+00:00
-- url     : https://prove2.me/theorems/babbb054-76db-5726-86d3-2ddd6355020f
-- title:
--   Labeled Multigraph: laplacian apply
-- statement:
--   The Labeled Multigraph construction uses the laplacian apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Laplacian.lean#L148-L151
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Laplacian.lean#L148-L151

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

theorem SquareMaximality.Multigraph.LabeledMultigraph.laplacian_apply (R : Type*) [CommRing R] [Fintype V] [Finite E] (u v : V) :
    G.laplacian R u v =
      if u = v then (G.degree u : R) else -(G.adjacencyMultiplicity u v : R) := by sorry

attribute [defeq] SquareMaximality.Multigraph.LabeledMultigraph.laplacian_apply
