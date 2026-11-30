-- Prove2me | Theorems.hex_85.hex_b4.Thm_GlobalTheory_rightConv_eq_smul_of_inner_translates
-- name    : GlobalTheory.rightConv_eq_smul_of_inner_translates
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:35:05.020355+00:00
-- url     : https://prove2.me/theorems/85b44490-2156-45da-b949-7260a5f88275
-- title:
--   Global Theory: right Conv eq smul of inner translates
-- statement:
--   The Global Theory construction uses the right Conv eq smul of inner translates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RightConvEqSmulOfInnerTranslates.lean#L9-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RightConvEqSmulOfInnerTranslates.lean#L9-L103

import Mathlib
import Definitions.hex_86.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FubiniRightConvolutionBoundedContinuousStatement
import Definitions.hex_c0.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfAeFundamentalDomainOfLeftInvariantStatement
import Definitions.hex_22.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousRightConvolutionBoundedIntegrableStatement
import Definitions.hex_5c.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RightConvEqSmulOfInnerTranslates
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

theorem GlobalTheory.rightConv_eq_smul_of_inner_translates : ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [Countable Γ] (μ : Measure G) [μ.IsHaarMeasure] (𝓕 : Set G), IsFundamentalDomain Γ 𝓕 μ → μ 𝓕 < ⊤ → ∀ {H : Subgroup G} (m : Measure H) [SFinite m] (α : H → ℂ), Integrable α m → ∀ (φ : G → ℂ), Continuous φ → ∀ B : ℝ, (∀ g, ‖φ g‖ ≤ B) → (∀ γ ∈ Γ, ∀ x, φ (γ * x) = φ x) → ∀ c : ℂ, (∀ h' : H, ∫ x in 𝓕, star (φ (x * (h' : G))) * (∫ h, α h * φ (x * (h : G)) ∂m) ∂μ = c * ∫ x in 𝓕, star (φ (x * (h' : G))) * φ x ∂μ) → ∀ x, ∫ h, α h * φ (x * (h : G)) ∂m = c * φ x := by sorry
