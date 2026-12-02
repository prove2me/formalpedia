-- Prove2me | Theorems.hex_7a.hex_32.Thm_SquareMaximality_Dual_rectangleDet_of_treeEquiv
-- name    : SquareMaximality.Dual.rectangleDet_of_treeEquiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:46:29.091191+00:00
-- url     : https://prove2.me/theorems/7a32765f-1483-5140-b744-16979ce04d69
-- title:
--   Dual: rectangle Det of tree Equiv
-- statement:
--   The full rectangle determinant follows from the labelled Matrix--Tree
--   cofactor interface once its spanning trees have been identified
--   with the explicit dual spanning trees.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/BoundaryDeterminants.lean#L751-L782
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/BoundaryDeterminants.lean#L751-L782

import Definitions.hex_7a.hex_a8.Def_SquareMaximality_Boundary_DeterminantSeries
import Definitions.hex_fc.hex_dc.Def_SquareMaximality_Dual_Components
import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Definitions.hex_dd.hex_34.Def_SquareMaximality_Multigraph_Contraction
import Definitions.hex_ff.hex_15.Def_SquareMaximality_Dual_BoundaryDeterminants
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
open Multigraph.LabeledMultigraph

theorem SquareMaximality.Dual.rectangleDet_of_treeEquiv
    (hMatrixTree : LabeledMultigraphCofactorInput.{0, 0})
    (R S : ℕ)
    (treeEquiv :
      {T : SimpleGraph {p : Point // p ∈ rectangle 0 0 (R + 1) (S + 1)} //
          T ≤ inducedGrid (rectangle 0 0 (R + 1) (S + 1)) ∧ T.IsTree} ≃
        (rectangleDual (R + 1) (S + 1)).SpanningTree) :
    (tauRect (R + 1) (S + 1) : ℝ) =
      Matrix.det
        (Boundary.fourIminusAdjacency (Boundary.faceIndices R S)) := by sorry
