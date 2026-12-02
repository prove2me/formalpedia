-- Prove2me | Theorems.hex_cc.hex_39.Thm_SquareMaximality_Dual_det_canonicalBoundaryContractedDual_eq_fourIminusAdjacency
-- name    : SquareMaximality.Dual.det_canonicalBoundaryContractedDual_eq_fourIminusAdjacency
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:46:37.699975+00:00
-- url     : https://prove2.me/theorems/cc396387-83ca-5475-ac0b-28e7f9cb7b4c
-- title:
--   Dual: det canonical Boundary Contracted Dual eq four Iminus Adjacency
-- statement:
--   The Dual construction uses the det canonical Boundary Contracted Dual eq four Iminus Adjacency property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/BoundaryDeterminants.lean#L971-L1004
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/BoundaryDeterminants.lean#L971-L1004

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

theorem SquareMaximality.Dual.det_canonicalBoundaryContractedDual_eq_fourIminusAdjacency
    (R S : ℕ) (A : Finset Point)
    (p : BoundaryContractionPresentation R S A) :
    ((Matrix.det ((canonicalBoundaryContractedDual R S A).reducedLaplacian ℤ
      (canonicalBoundaryContractionRoot R S A)) : ℤ) : ℝ) =
      Matrix.det (Boundary.fourIminusAdjacency
        (Boundary.unmarkedFaces R S
          (canonicalBoundaryNaturalVacancies R S A))) := by sorry
