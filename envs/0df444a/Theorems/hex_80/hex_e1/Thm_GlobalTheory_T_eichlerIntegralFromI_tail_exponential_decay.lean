-- Prove2me | Theorems.hex_80.hex_e1.Thm_GlobalTheory_T_eichlerIntegralFromI_tail_exponential_decay
-- name    : GlobalTheory.T.eichlerIntegralFromI_tail_exponential_decay
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:17:26.169135+00:00
-- url     : https://prove2.me/theorems/80e1a161-315d-56e4-a74c-ae3a99d3a1db
-- title:
--   T: eichler Integral From I tail exponential decay
-- statement:
--   The T construction uses the eichler Integral From I tail exponential decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EichlerIntegralFromITailExponentialDecayStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EichlerIntegralFromITailExponentialDecayStatement.lean#L8-L9

import Mathlib
import Definitions.hex_ab.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralFromITailExponentialDecay
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_74.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralFromITailExponentialDecayStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eichlerIntegralFromI_tail_exponential_decay : ∀ (w : ℕ) (F : ℍ → ℂ) (C c : ℝ), MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F → 0 < c → (∀ τ : ℍ, 1 ≤ τ.im → ‖F τ‖ ≤ C * Real.exp (-c * τ.im)) → ∃ (L : ℂ[X]) (C' : ℝ), ∀ τ : ℍ, 1 ≤ τ.im → ∀ j ≤ w, ‖(eichler w F τ - L).coeff j‖ ≤ C' * Real.exp (-c * τ.im) * (1 + ‖(τ : ℂ)‖) ^ w := by sorry
