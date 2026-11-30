-- Prove2me | Theorems.hex_7c.hex_46.Thm_P2M_GroundTheory_Heights__Heights_AreaGraphPiece_adjoint_graphLin_comp_1b8b5de698b2
-- name    : P2M_GroundTheory_Heights__Heights_AreaGraphPiece_adjoint_graphLin_comp_1b8b5de698b2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T00:15:39.146402+00:00
-- url     : https://prove2.me/theorems/7c4619da-0fe4-474c-8c58-e6daea06f62e
-- title:
--   P2 M Ground Theory Heights  Heights Area Graph Piece adjoint graph Lin comp 1b8b5de698b2: P2 M Ground Theory Heights  Heights Area Graph Piece adjoint graph Lin comp 1b8b5de698b2
-- statement:
--   The P2 M Ground Theory Heights  Heights Area Graph Piece adjoint graph Lin comp 1b8b5de698b2 construction uses the P2 M Ground Theory Heights  Heights Area Graph Piece adjoint graph Lin comp 1b8b5de698b2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PAreaGraphPiece.lean#L77-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PAreaGraphPiece.lean#L77-L89

import Mathlib
import Definitions.hex_7b.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StAreaGraphPiece
import Definitions.hex_e0.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_VolumeLtHausdorffUnitBallTwenty
import Definitions.hex_25.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PAreaGraphPiece
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MeasureTheory Module
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
open GroundTheory.Heights₂.Heights.AreaGraphPiece
variable {k m : ℕ}

theorem P2M_GroundTheory_Heights__Heights_AreaGraphPiece_adjoint_graphLin_comp_1b8b5de698b2 (A : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    LinearMap.adjoint (graphLin A) ∘ₗ graphLin A =
      (1 : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k)) +
        LinearMap.adjoint (A : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) ∘ₗ
          (A : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AreaGraphPiece».«adjoint_graphLin_comp» := P2M_GroundTheory_Heights__Heights_AreaGraphPiece_adjoint_graphLin_comp_1b8b5de698b2
