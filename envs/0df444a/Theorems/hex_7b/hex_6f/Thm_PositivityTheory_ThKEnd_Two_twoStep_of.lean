-- Prove2me | Theorems.hex_7b.hex_6f.Thm_PositivityTheory_ThKEnd_Two_twoStep_of
-- name    : PositivityTheory.ThKEnd.Two.twoStep_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:43:46.71188+00:00
-- url     : https://prove2.me/theorems/7b6f48c5-dd26-5d7a-a05a-32e6aa29d61c
-- title:
--   Two: two Step of
-- statement:
--   The Two construction uses the two Step of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/TwoStepOf.lean#L104-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/TwoStepOf.lean#L104-L105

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

theorem PositivityTheory.ThKEnd.Two.twoStep_of (hW : WeilConv) (hD : KDecay) (hS : SplitEx) (hP : Tow.PlaneSkew) (hI : Iwa) (hA : IAut) (hR : SigRe) : TwoStep := by sorry
