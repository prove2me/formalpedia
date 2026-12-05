-- Prove2me | Theorems.hex_51.hex_a4.Thm_GlobalTheory_ThK_Dbl_Dense_ext_trace
-- name    : GlobalTheory.ThK.Dbl.Dense.ext_trace
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:46:19.635918+00:00
-- url     : https://prove2.me/theorems/51a43f8e-175f-597c-8e03-c373e044a345
-- title:
--   Dense: ext trace
-- statement:
--   The Dense construction uses the ext trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/ExistsIsGauss.lean#L43-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/ExistsIsGauss.lean#L43-L55

import Mathlib
import Definitions.hex_d3.hex_4f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SchToPol
import Definitions.hex_89.hex_90.Def_Development_WeilBound_ThetaLifts_LatticeBasics_DenseG
import Definitions.hex_fb.hex_89.Def_Development_WeilBound_ThetaLifts_LatticeBasics_DenseM
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_ec.hex_00.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsRealStructure
import Definitions.hex_80.hex_9f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsIsGauss
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.ThK.Dbl.Dense
open GlobalTheory.CompanionTheory.CMAdele
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.Dbl.Dense.ext_trace (h : IsCMExt F E σ) {w : InfinitePlace F} (τ : EmbOver E w) (z : AE F E) :
    InfinitePlace.Completion.extensionEmbedding w ((Algebra.trace (AF F) (AE F E) z).1 w) = piInf τ z + piInf τ (cA σ z) := by sorry
