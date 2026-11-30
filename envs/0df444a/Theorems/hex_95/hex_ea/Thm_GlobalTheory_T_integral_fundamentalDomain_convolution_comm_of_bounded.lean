-- Prove2me | Theorems.hex_95.hex_ea.Thm_GlobalTheory_T_integral_fundamentalDomain_convolution_comm_of_bounded
-- name    : GlobalTheory.T.integral_fundamentalDomain_convolution_comm_of_bounded
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:27:18.610369+00:00
-- url     : https://prove2.me/theorems/95ea29c9-6d04-41ae-b1db-89a8da44417f
-- title:
--   T: integral fundamental Domain convolution comm of bounded
-- statement:
--   The T construction uses the integral fundamental Domain convolution comm of bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FubiniRightConvolutionBoundedContinuousStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FubiniRightConvolutionBoundedContinuousStatement.lean#L5-L6

import Mathlib
import Definitions.hex_33.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FubiniRightConvolutionBoundedContinuous
import Definitions.hex_86.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FubiniRightConvolutionBoundedContinuousStatement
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

theorem GlobalTheory.T.integral_fundamentalDomain_convolution_comm_of_bounded : ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {H : Subgroup G} (μ : Measure G) (𝓕 : Set G), μ 𝓕 < ⊤ → ∀ (m : Measure H) [SFinite m] (α : H → ℂ), Integrable α m → ∀ (ψ φ : G → ℂ), Continuous ψ → Continuous φ → ∀ (A B : ℝ), (∀ g, ‖ψ g‖ ≤ A) → (∀ g, ‖φ g‖ ≤ B) → IntegrableOn (fun x => ψ x * ∫ h, α h * φ (x * (h : G)) ∂m) 𝓕 μ ∧ Integrable (fun h : H => α h * ∫ x in 𝓕, ψ x * φ (x * (h : G)) ∂μ) m ∧ ∫ x in 𝓕, ψ x * (∫ h, α h * φ (x * (h : G)) ∂m) ∂μ = ∫ h, α h * (∫ x in 𝓕, ψ x * φ (x * (h : G)) ∂μ) ∂m := by sorry
