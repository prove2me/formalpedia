-- Prove2me | Theorems.hex_4c.hex_e4.Thm_PositivityTheory_ThKCT_unfold_of
-- name    : PositivityTheory.ThKCT.unfold_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:56:20.457485+00:00
-- url     : https://prove2.me/theorems/4ce464f4-da68-5a94-a37d-ff1d4ea35658
-- title:
--   Th KCT: unfold of
-- statement:
--   The Th KCT construction uses the unfold of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/Unfold.lean#L44-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/Unfold.lean#L44-L113

import Definitions.hex_7b.hex_bc.Def_Development_WeilBound_ThetaLifts_SmallCones_FcCols
import Definitions.hex_13.hex_93.Def_Development_WeilBound_ThetaLifts_SmallCones_UnfMain
import Definitions.hex_20.hex_ac.Def_Development_WeilBound_ThetaLifts_SmallCones_StabDec
import Definitions.hex_74.hex_6c.Def_Development_WeilBound_ThetaLifts_SmallCones_IdeleTop
import Definitions.hex_ec.hex_51.Def_Development_WeilBound_ThetaLifts_SmallCones_Unfold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK Fr Unf
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.ThKCT.unfold_of : Unfold := by sorry
