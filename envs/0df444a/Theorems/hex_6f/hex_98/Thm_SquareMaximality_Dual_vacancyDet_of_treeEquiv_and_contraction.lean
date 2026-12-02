-- Prove2me | Theorems.hex_6f.hex_98.Thm_SquareMaximality_Dual_vacancyDet_of_treeEquiv_and_contraction
-- name    : SquareMaximality.Dual.vacancyDet_of_treeEquiv_and_contraction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:46:40.587167+00:00
-- url     : https://prove2.me/theorems/6f98efd2-9b34-5ecd-8a54-d8a845ca78c0
-- title:
--   Dual: vacancy Det of tree Equiv and contraction
-- statement:
--   The Dual construction uses the vacancy Det of tree Equiv and contraction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/BoundaryDeterminants.lean#L1006-L1045
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/BoundaryDeterminants.lean#L1006-L1045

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
noncomputable section
attribute [local instance] SquareMaximality.Dual.canonicalBoundaryContractedVertexFintype
attribute [local instance] SquareMaximality.Dual.canonicalBoundaryContractedVertexDecidableEq

theorem SquareMaximality.Dual.vacancyDet_of_treeEquiv_and_contraction
    (hMatrixTree : LabeledMultigraphCofactorInput.{0, 0})
    (R S : ℕ) (A : Finset Point)
    (treeEquiv :
      SimpleSpanningTreeType
        (inducedGrid (rectangle 0 0 (R + 1) (S + 1) \
          Boundary.canonicalBoundary R S A)) ≃
        (canonicalBoundaryContractedDual R S A).SpanningTree)
    (p : BoundaryContractionPresentation R S A) :
    (tau (rectangle 0 0 (R + 1) (S + 1) \
      Boundary.canonicalBoundary R S A) : ℝ) =
      Matrix.det (Boundary.fourIminusAdjacency
        (Boundary.unmarkedFaces R S
          (canonicalBoundaryNaturalVacancies R S A))) := by sorry
