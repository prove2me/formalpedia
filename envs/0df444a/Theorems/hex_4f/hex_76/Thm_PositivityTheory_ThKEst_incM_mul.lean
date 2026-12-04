-- Prove2me | Theorems.hex_4f.hex_76.Thm_PositivityTheory_ThKEst_incM_mul
-- name    : PositivityTheory.ThKEst.incM_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:41:10.625646+00:00
-- url     : https://prove2.me/theorems/4f767c47-602d-5915-9bd6-aea0a05528e3
-- title:
--   Th KEst: inc M mul
-- statement:
--   The Th KEst construction uses the inc M mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/IntMvPolynomialCoeffAbsSumMulLe.lean#L64-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/IntMvPolynomialCoeffAbsSumMulLe.lean#L64-L65

import Definitions.hex_9c.hex_f4.Def_Development_WeilBound_ThetaLifts_FrameEstimates_UFinMulRId
import Definitions.hex_9f.hex_ee.Def_Development_WeilBound_ThetaLifts_FrameEstimates_IntMvPolynomialCoeffAbsSumMulLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
omit [NumberField E]

theorem PositivityTheory.ThKEst.incM_mul {a b c : ℕ} (A : Matrix (Fin a) (Fin b) E) (B : Matrix (Fin b) (Fin c) E) :
    incM F (A * B) = incM F A * incM F B := by sorry
