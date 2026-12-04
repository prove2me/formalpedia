-- Prove2me | Theorems.hex_57.hex_5d.Thm_PositivityTheory_ThKEst_soDecay_of
-- name    : PositivityTheory.ThKEst.soDecay_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:13:03.810234+00:00
-- url     : https://prove2.me/theorems/575da93f-3c95-57c5-8f66-7b6a78c45382
-- title:
--   Th KEst: so Decay of
-- statement:
--   The Th KEst construction uses the so Decay of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/ThickFrames.lean#L156-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/ThickFrames.lean#L156-L174

import Definitions.hex_02.hex_42.Def_Development_WeilBound_ThetaLifts_FrameEstimates_HodgeTateFromSandwich
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_f3.hex_6f.Def_Development_WeilBound_ThetaLifts_FrameEstimates_ThickFrames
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

theorem PositivityTheory.ThKEst.soDecay_of (hS : SoSemi) (hF : SoFin) : SoDecay := by sorry
