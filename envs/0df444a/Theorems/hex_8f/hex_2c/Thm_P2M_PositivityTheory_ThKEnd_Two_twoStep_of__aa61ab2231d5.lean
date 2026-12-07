-- Prove2me | Theorems.hex_8f.hex_2c.Thm_P2M_PositivityTheory_ThKEnd_Two_twoStep_of__aa61ab2231d5
-- name    : P2M_PositivityTheory_ThKEnd_Two_twoStep_of__aa61ab2231d5
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T20:08:13.036705+00:00
-- url     : https://prove2.me/theorems/8f2c9eab-6fee-5d12-a163-b2fc5a2fbd43
-- title:
--   P2 M Positivity Theory Th KEnd Two two Step of  aa61ab2231d5: P2 M Positivity Theory Th KEnd Two two Step of  aa61ab2231d5
-- statement:
--   The P2 M Positivity Theory Th KEnd Two two Step of  aa61ab2231d5 construction uses the P2 M Positivity Theory Th KEnd Two two Step of  aa61ab2231d5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/TwoStepOf.lean#L22-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/TwoStepOf.lean#L22-L102

import Definitions.hex_8b.hex_13.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_SpanPairIff
import Definitions.hex_df.hex_4d.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_SigSplitOf
import Definitions.hex_83.hex_53.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_ExistsAbsGt
import Definitions.hex_0f.hex_c7.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_TwoStepOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Two
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKG PositivityTheory.ThKEnd.Grp PositivityTheory.ThKG.Tow.Levi
open GlobalTheory.Doubling (absE)
open GlobalTheory.Eis.Conv (halfE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_PositivityTheory_ThKEnd_Two_twoStep_of__aa61ab2231d5 (hM : SigMod) (hS : SigSplit) (hI : Iwa) (hA : IAut) : TwoStep := by sorry

alias «PositivityTheory».«ThKEnd».«Two».«twoStep_of'» := P2M_PositivityTheory_ThKEnd_Two_twoStep_of__aa61ab2231d5
