-- Prove2me | Theorems.hex_51.hex_83.Thm_PositivityTheory_ThKEst_iCont_of
-- name    : PositivityTheory.ThKEst.iCont_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:02:33.15583+00:00
-- url     : https://prove2.me/theorems/51832069-aea3-5429-981a-1db7c608ca19
-- title:
--   Th KEst: i Cont of
-- statement:
--   The Th KEst construction uses the i Cont of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/IContOf.lean#L14-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/IContOf.lean#L14-L25

import Definitions.hex_d7.hex_b2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_DomContinuous
import Definitions.hex_06.hex_a7.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanConj
import Definitions.hex_76.hex_ac.Def_Development_WeilBound_ThetaLifts_FrameEstimates_IContOf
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

theorem PositivityTheory.ThKEst.iCont_of (hB : ThetaBasic) (hT : GrpTop) (hE : EpsOf) (hW : DomWeil) (hS : DomSoU) (hF : SoFin) :
    PositivityTheory.ThKF.ICont := by sorry
