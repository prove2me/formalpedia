-- Prove2me | Theorems.hex_c4.hex_02.Thm_GlobalTheory_TransConstForm_main_of
-- name    : GlobalTheory.TransConstForm.main_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:58:33.745136+00:00
-- url     : https://prove2.me/theorems/c4026eda-4d81-59cc-9aea-f2d07ddbb2d6
-- title:
--   Trans Const Form: main of
-- statement:
--   The Trans Const Form construction uses the main of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslationInvariantFormConstL2.lean#L179-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslationInvariantFormConstL2.lean#L179-L255

import Mathlib
import Definitions.hex_d7.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationInvariantSchwartzUnique
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzMapBarrelledSpace
import Definitions.hex_a8.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzCompactSupportDenseStatement
import Definitions.hex_47.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzPairingContinuousFunctionalStatement
import Definitions.hex_bd.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealCompactPartitionUnityStatement
import Definitions.hex_d7.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationIsometrySchwartzOperatorStatement
import Definitions.hex_31.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationInvariantFormConstL2
import Theorems.hex_a6.hex_74.Thm_PI_EagonNorthcottZ_main_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped SchwartzMap
noncomputable section
open GlobalTheory GlobalTheory.TransConstForm
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem GlobalTheory.TransConstForm.main_of [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
    (T : 𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ))
    (htr : ∀ (a : V) (f f' g g' : 𝓢(V, ℂ)), (∀ x, f' x = f (x + a)) → (∀ x, g' x = g (x + a)) →
      ∫ x, T f' x * starRingEnd ℂ (T g' x) ∂μ = ∫ x, T f x * starRingEnd ℂ (T g x) ∂μ)
    (hmul : ∀ (m f f' g g' : 𝓢(V, ℂ)), (∀ x, f' x = m x * f x) → (∀ x, g' x = starRingEnd ℂ (m x) * g x) →
      ∫ x, T f' x * starRingEnd ℂ (T g x) ∂μ = ∫ x, T f x * starRingEnd ℂ (T g' x) ∂μ) :
    ∃ c : ℂ, ∀ f g : 𝓢(V, ℂ),
      ∫ x, T f x * starRingEnd ℂ (T g x) ∂μ = c * ∫ x, f x * starRingEnd ℂ (g x) ∂μ := by sorry
