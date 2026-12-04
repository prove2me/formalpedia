-- Prove2me | Theorems.hex_69.hex_29.Thm_PositivityTheory_ThKEst_LatArchPf_incM_mul
-- name    : PositivityTheory.ThKEst.LatArchPf.incM_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:06:11.129186+00:00
-- url     : https://prove2.me/theorems/69295f7c-1ca0-551a-80fe-29da0bb9be97
-- title:
--   Lat Arch Pf: inc M mul
-- statement:
--   The Lat Arch Pf construction uses the inc M mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/LatArch.lean#L66-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/LatArch.lean#L66-L67

import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_f8.hex_ca.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LatArch
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEst PositivityTheory.ThKEst.LatArchPf
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.ThKEst.LatArchPf.incM_mul {n : ℕ} (x y : Matrix (Fin n) (Fin n) E) : incM F (x * y) = incM F x * incM F y := by sorry
