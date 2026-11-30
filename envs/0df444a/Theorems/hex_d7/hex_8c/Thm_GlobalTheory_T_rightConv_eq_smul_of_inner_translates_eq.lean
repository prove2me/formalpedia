-- Prove2me | Theorems.hex_d7.hex_8c.Thm_GlobalTheory_T_rightConv_eq_smul_of_inner_translates_eq
-- name    : GlobalTheory.T.rightConv_eq_smul_of_inner_translates_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:34:06.016439+00:00
-- url     : https://prove2.me/theorems/d78cb16c-1d2a-5299-81b5-532115f6f7dc
-- title:
--   T: right Conv eq smul of inner translates eq
-- statement:
--   The T construction uses the right Conv eq smul of inner translates eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RightConvEqSmulOfInnerTranslatesStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RightConvEqSmulOfInnerTranslatesStatement.lean#L8-L9

import Mathlib
import Definitions.hex_5c.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RightConvEqSmulOfInnerTranslates
import Definitions.hex_86.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FubiniRightConvolutionBoundedContinuousStatement
import Definitions.hex_c0.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfAeFundamentalDomainOfLeftInvariantStatement
import Definitions.hex_22.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousRightConvolutionBoundedIntegrableStatement
import Definitions.hex_ab.hex_95.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RightConvEqSmulOfInnerTranslatesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rightConv_eq_smul_of_inner_translates_eq : ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [Countable Γ] (μ : Measure G) [μ.IsHaarMeasure] (𝓕 : Set G), IsFundamentalDomain Γ 𝓕 μ → μ 𝓕 < ⊤ → ∀ {H : Subgroup G} (m : Measure H) [SFinite m] (α : H → ℂ), Integrable α m → ∀ (φ : G → ℂ), Continuous φ → ∀ B : ℝ, (∀ g, ‖φ g‖ ≤ B) → (∀ γ ∈ Γ, ∀ x, φ (γ * x) = φ x) → ∀ c : ℂ, (∀ h' : H, ∫ x in 𝓕, star (φ (x * (h' : G))) * (∫ h, α h * φ (x * (h : G)) ∂m) ∂μ = c * ∫ x in 𝓕, star (φ (x * (h' : G))) * φ x ∂μ) → ∀ x, ∫ h, α h * φ (x * (h : G)) ∂m = c * φ x := by sorry
