-- Prove2me | Theorems.hex_b2.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_gram_det_eq_of_span_eq_f139998770b0
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_gram_det_eq_of_span_eq_f139998770b0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:29:27.033251+00:00
-- url     : https://prove2.me/theorems/b2ea470d-129a-5497-b931-fbc8d0c8e5b3
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Matrix Chart gram det eq of span eq f139998770b0: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Matrix Chart gra
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Matrix Chart gram det eq of span eq f139998770b0 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Matrix Chart gram det eq of span eq f139998770b0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MatrixCharts/CovolumeLeadingEqGramCovolFirstBlock.lean#L346-L393
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MatrixCharts/CovolumeLeadingEqGramCovolFirstBlock.lean#L346-L393

import Mathlib
import Definitions.hex_91.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_Statements
import Definitions.hex_58.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_IsOpenKappaOpenNeighbourhood
import Definitions.hex_92.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_CovolumeLeadingEqGramCovolFirstBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.MatrixChart
open Matrix
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_gram_det_eq_of_span_eq_f139998770b0 {g q k : ℕ} (Y : Matrix (Fin g) (Fin g) ℝ)
    (v : Fin k → Fin g → ℂ) (hv : LinearIndependent ℤ v) (b : Fin q → Fin g → ℂ)
    (hb : LinearIndependent ℤ b)
    (hspan : Submodule.span ℤ (Set.range b) = Submodule.span ℤ (Set.range v)) :
    (Matrix.of fun i j => realIP Y (b i) (b j)).det =
      (Matrix.of fun i j => realIP Y (v i) (v j)).det := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«MatrixChart».«gram_det_eq_of_span_eq» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_gram_det_eq_of_span_eq_f139998770b0
