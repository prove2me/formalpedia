-- Prove2me | Theorems.hex_b7.hex_fe.Thm_P2M_PositivityTheory_ThKEst_sqAll_of__f74ff45129ec
-- name    : P2M_PositivityTheory_ThKEst_sqAll_of__f74ff45129ec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:51:11.684974+00:00
-- url     : https://prove2.me/theorems/b7fe2c6a-c47f-53e5-b48d-45978d26ba93
-- title:
--   P2 M Positivity Theory Th KEst sq All of  f74ff45129ec: P2 M Positivity Theory Th KEst sq All of  f74ff45129ec
-- statement:
--   The P2 M Positivity Theory Th KEst sq All of  f74ff45129ec construction uses the P2 M Positivity Theory Th KEst sq All of  f74ff45129ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/SqAllC.lean#L103-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/SqAllC.lean#L103-L111

import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_33.hex_81.Def_Development_WeilBound_ThetaLifts_FrameEstimates_Parity
import Definitions.hex_d0.hex_df.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SqAllC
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

theorem P2M_PositivityTheory_ThKEst_sqAll_of__f74ff45129ec (hS : CoefSum) (hE : CoefEq) (hB : CoefBd) : SqAll := by sorry

alias «PositivityTheory».«ThKEst».«sqAll_of'» := P2M_PositivityTheory_ThKEst_sqAll_of__f74ff45129ec
