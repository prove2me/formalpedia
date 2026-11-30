-- Prove2me | Theorems.hex_d1.hex_95.Thm_GlobalTheory_T_cuspForm_slash_mdifferentiable_and_exp_decay
-- name    : GlobalTheory.T.cuspForm_slash_mdifferentiable_and_exp_decay
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:21:44.217841+00:00
-- url     : https://prove2.me/theorems/d195d7f5-091f-54c8-a0a4-6e1f314dd109
-- title:
--   T: cusp Form slash mdifferentiable and exp decay
-- statement:
--   The T construction uses the cusp Form slash mdifferentiable and exp decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CuspFormSlashHoloDecayStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CuspFormSlashHoloDecayStatement.lean#L9-L10

import Mathlib
import Definitions.hex_b1.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFormSlashHoloDecay
import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_c2.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFormSlashHoloDecayStatement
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

theorem GlobalTheory.T.cuspForm_slash_mdifferentiable_and_exp_decay : ∀ (Γ : Subgroup SL(2, ℤ)) (k : ℤ), Γ.FiniteIndex → ∀ (f : CuspForm Γ k) (σ : SL(2, ℤ)), MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (⇑f ∣[k] σ) ∧ ∃ C c : ℝ, 0 < c ∧ ∀ τ : ℍ, 1 ≤ τ.im → ‖(⇑f ∣[k] σ) τ‖ ≤ C * Real.exp (-c * τ.im) := by sorry
