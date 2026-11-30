-- Prove2me | Theorems.hex_6e.hex_c8.Thm_GlobalTheory_ode_coeff_zero_of_decay_ends
-- name    : GlobalTheory.ode_coeff_zero_of_decay_ends
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:04:55.482461+00:00
-- url     : https://prove2.me/theorems/6ec8d048-1879-521a-87be-7dd67fc6ba6b
-- title:
--   Global Theory: ode coeff zero of decay ends
-- statement:
--   The Global Theory construction uses the ode coeff zero of decay ends property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoeffEqZeroOfExpDecayOfIntegralIdentity.lean#L9-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoeffEqZeroOfExpDecayOfIntegralIdentity.lean#L9-L68

import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_b0.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffEqZeroOfExpDecayOfIntegralIdentity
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
open Filter Topology Set MeasureTheory
open GlobalTheory

theorem GlobalTheory.ode_coeff_zero_of_decay_ends : ∀ (v : ℝ → ℂ) (K c : ℂ) (C α β : ℝ) (w : ℕ), 1 ≤ w → 0 < α → 0 < β → K ≠ 0 → (∀ y : ℝ, 0 < y → ‖v y‖ ≤ C * y ^ ((w : ℝ) / 2) * Real.exp (-α * y)) → (∀ a b : ℝ, 0 < a → a ≤ b → v b - v a = K * c * ∫ y in a..b, (y : ℂ) ^ w * (Real.exp (-β * y) : ℂ)) → c = 0 := by sorry
