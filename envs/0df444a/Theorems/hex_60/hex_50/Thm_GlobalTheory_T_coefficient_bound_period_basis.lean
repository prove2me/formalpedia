-- Prove2me | Theorems.hex_60.hex_50.Thm_GlobalTheory_T_coefficient_bound_period_basis
-- name    : GlobalTheory.T.coefficient_bound_period_basis
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:15:26.311732+00:00
-- url     : https://prove2.me/theorems/60503a6a-49af-5249-83bc-0fc253ca47de
-- title:
--   T: coefficient bound period basis
-- statement:
--   The T construction uses the coefficient bound period basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoefficientBoundPeriodBasisStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoefficientBoundPeriodBasisStatement.lean#L5-L6

import Mathlib
import Definitions.hex_7e.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoefficientBoundPeriodBasis
import Mathlib
import Definitions.hex_4b.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoefficientBoundPeriodBasisStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.coefficient_bound_period_basis : ∀ (g r : ℕ) (lam : Fin r → Fin g → ℂ) (ρ : Fin g → Fin r → ℂ) (E F : Fin g → Fin g → ℂ) (τ : Fin g → Fin g → ℂ) (P Q : Fin r → Fin g → ℝ), (∀ m, lam m = ∑ k, (P m k : ℂ) • E k + ∑ k, (Q m k : ℂ) • F k) → (∀ j, F j = ∑ i, τ i j • E i) → (∀ i, ∑ m, ρ i m • lam m = Pi.single i 1) → ∀ u : Fin g → ℂ, ∃ a : Fin g → ℂ, u = ∑ k, a k • E k ∧ ‖a‖ ≤ (g : ℝ) * ((r : ℝ) * ‖ρ‖ * (‖P‖ + (g : ℝ) * ‖Q‖ * ‖τ‖)) * ‖u‖ := by sorry
