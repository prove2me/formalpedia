-- Prove2me | Theorems.hex_c4.hex_bd.Thm_PositivityTheory_ThKEst_umgLin_of
-- name    : PositivityTheory.ThKEst.umgLin_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:28:45.431881+00:00
-- url     : https://prove2.me/theorems/c4bd74a4-49a0-55e5-b656-df83223c94fe
-- title:
--   Th KEst: umg Lin of
-- statement:
--   The Th KEst construction uses the umg Lin of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/UMGLin.lean#L16-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/UMGLin.lean#L16-L37

import Definitions.hex_1b.hex_47.Def_Development_WeilBound_ThetaLifts_FrameEstimates_TowerRallisLemma
import Definitions.hex_0f.hex_bf.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LatSumRedH
import Definitions.hex_73.hex_85.Def_Development_WeilBound_ThetaLifts_FrameEstimates_UMGLin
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

theorem PositivityTheory.ThKEst.umgLin_of : UMGLin := by sorry
