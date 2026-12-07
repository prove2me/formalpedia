-- Prove2me | Theorems.hex_62.hex_87.Thm_PositivityTheory_ThKEst_lintegral_sq_schwartz_gen
-- name    : PositivityTheory.ThKEst.lintegral_sq_schwartz_gen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:37:17.755793+00:00
-- url     : https://prove2.me/theorems/62870dbb-5c1a-512f-8734-4371cd92f071
-- title:
--   Th KEst: lintegral sq schwartz gen
-- statement:
--   The Th KEst construction uses the lintegral sq schwartz gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/CoefEq.lean#L60-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/CoefEq.lean#L60-L65

import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_ef.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarAdelicVectorsBoundsPureTensorsSlices
import Definitions.hex_59.hex_a3.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CoefEq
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
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem PositivityTheory.ThKEst.lintegral_sq_schwartz_gen {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {m : MeasurableSpace V} (hB : BorelSpace V) (μ : Measure V) (hμ : μ.IsAddHaarMeasure) (f : SchwartzMap V ℂ) :
    ∫⁻ z, ‖f z‖ₑ ^ 2 ∂μ ≠ ⊤ := by sorry
