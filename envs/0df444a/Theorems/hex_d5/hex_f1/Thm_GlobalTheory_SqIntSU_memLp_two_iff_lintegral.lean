-- Prove2me | Theorems.hex_d5.hex_f1.Thm_GlobalTheory_SqIntSU_memLp_two_iff_lintegral
-- name    : GlobalTheory.SqIntSU.memLp_two_iff_lintegral
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:08:16.535604+00:00
-- url     : https://prove2.me/theorems/d5f15cb1-2c70-5c30-b3e5-cbf9cdfadf92
-- title:
--   Sq Int SU: mem Lp two iff lintegral
-- statement:
--   The Sq Int SU construction uses the mem Lp two iff lintegral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SquareIntegrableIffExtension.lean#L199-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SquareIntegrableIffExtension.lean#L199-L205

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_77.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SquareIntegrableIffExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace ENNReal
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.SqIntSU
attribute [local instance] circleBorelMS circleBorelSpace locallyCompact_special secondCountable_special sigmaCompact_special

theorem GlobalTheory.SqIntSU.memLp_two_iff_lintegral {X : Type} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopologyEither X ℂ] (μ : Measure X) (f : X → ℂ) (hf : Continuous f) :
    MemLp f 2 μ ↔ ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ < ∞ := by sorry
