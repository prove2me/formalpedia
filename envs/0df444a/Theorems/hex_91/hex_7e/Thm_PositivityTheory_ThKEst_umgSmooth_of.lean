-- Prove2me | Theorems.hex_91.hex_7e.Thm_PositivityTheory_ThKEst_umgSmooth_of
-- name    : PositivityTheory.ThKEst.umgSmooth_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:13:05.622885+00:00
-- url     : https://prove2.me/theorems/917ecd72-1454-5ab0-a5fe-0a1d102ab69a
-- title:
--   Th KEst: umg Smooth of
-- statement:
--   The Th KEst construction uses the umg Smooth of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/UMGSmooth.lean#L37-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/UMGSmooth.lean#L37-L48

import Definitions.hex_1b.hex_47.Def_Development_WeilBound_ThetaLifts_FrameEstimates_TowerRallisLemma
import Definitions.hex_84.hex_9a.Def_Development_WeilBound_ThetaLifts_FrameEstimates_UMGSmoothA
import Definitions.hex_f0.hex_3b.Def_Development_WeilBound_ThetaLifts_FrameEstimates_UMGSmooth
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
open scoped Matrix.Norms.Operator

theorem PositivityTheory.ThKEst.umgSmooth_of (hL : LinDer) (hG : LineGen) : UMGSmooth := by sorry
