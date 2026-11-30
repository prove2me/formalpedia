-- Prove2me | Theorems.hex_d0.hex_e0.Thm_GlobalTheory_HeckeFamilyMatrices_evalDiag_T_invariant
-- name    : GlobalTheory.HeckeFamilyMatrices.evalDiag_T_invariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:17:54.270357+00:00
-- url     : https://prove2.me/theorems/d0e00202-baea-5893-b3e9-ecd2657fb3c6
-- title:
--   Hecke Family Matrices: eval Diag T invariant
-- statement:
--   The Hecke Family Matrices construction uses the eval Diag T invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EvalDiagPolyValuedInvariantTranslationTZpowMul.lean#L26-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EvalDiagPolyValuedInvariantTranslationTZpowMul.lean#L26-L40

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_88.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalPolyDegreeSlashAction
import Definitions.hex_26.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalDiagPolyValuedInvariantTranslationTZpowMul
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
open GlobalTheory GlobalTheory.HeckeFamilyMatrices

theorem GlobalTheory.HeckeFamilyMatrices.evalDiag_T_invariant : ∀ (w n : ℕ) (V : ℍ → ℂ[X]), (∀ τ, V τ ∈ degreeLT ℂ (w + 1)) → (∀ τ : ℍ, slP w (mat (ModularGroup.T ^ (n : ℤ))) (V (ModularGroup.T ^ (n : ℤ) • τ)) = V τ) → ∀ (m : ℤ) (τ : ℍ), (V (ModularGroup.T ^ ((n : ℤ) * m) • τ)).eval ((ModularGroup.T ^ ((n : ℤ) * m) • τ : ℍ) : ℂ) = (V τ).eval (τ : ℂ) := by sorry
