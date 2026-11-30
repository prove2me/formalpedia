-- Prove2me | Theorems.hex_8e.hex_c5.Thm_GlobalTheory_fubini_right_convolution_bounded_continuous
-- name    : GlobalTheory.fubini_right_convolution_bounded_continuous
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:57:36.792899+00:00
-- url     : https://prove2.me/theorems/8ec5cdcf-a6a7-432a-a835-181aa520e978
-- title:
--   Global Theory: fubini right convolution bounded continuous
-- statement:
--   The Global Theory construction uses the fubini right convolution bounded continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FubiniRightConvolutionBoundedContinuous.lean#L6-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FubiniRightConvolutionBoundedContinuous.lean#L6-L50

import Mathlib
import Definitions.hex_33.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FubiniRightConvolutionBoundedContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory

theorem GlobalTheory.fubini_right_convolution_bounded_continuous
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {H : Subgroup G} (μ : Measure G) (𝓕 : Set G)
    (h𝓕 : μ 𝓕 < ⊤) (m : Measure H) [SFinite m] (α : H → ℂ) (hα : Integrable α m)
    (ψ φ : G → ℂ) (hψ : Continuous ψ) (hφ : Continuous φ) (A B : ℝ)
    (hA : ∀ g, ‖ψ g‖ ≤ A) (hB : ∀ g, ‖φ g‖ ≤ B) :
    IntegrableOn (fun x => ψ x * ∫ h, α h * φ (x * (h : G)) ∂m) 𝓕 μ ∧
    Integrable (fun h : H => α h * ∫ x in 𝓕, ψ x * φ (x * (h : G)) ∂μ) m ∧
    ∫ x in 𝓕, ψ x * (∫ h, α h * φ (x * (h : G)) ∂m) ∂μ
      = ∫ h, α h * (∫ x in 𝓕, ψ x * φ (x * (h : G)) ∂μ) ∂m := by sorry
