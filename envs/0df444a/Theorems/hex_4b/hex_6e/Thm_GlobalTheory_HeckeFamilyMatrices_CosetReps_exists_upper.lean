-- Prove2me | Theorems.hex_4b.hex_6e.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_exists_upper
-- name    : GlobalTheory.HeckeFamilyMatrices.CosetReps.exists_upper
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:07:09.510643+00:00
-- url     : https://prove2.me/theorems/4b6e32bf-a9f7-4134-8df5-670a1c9e74a9
-- title:
--   Coset Reps: exists upper
-- statement:
--   The Coset Reps construction uses the exists upper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeDoubleCosetRepsGammaOneGammaZeroLevel.lean#L66-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeDoubleCosetRepsGammaOneGammaZeroLevel.lean#L66-L107

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_38.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeDoubleCosetRepsGammaOneGammaZeroLevel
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
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.CosetReps
open Matrix

theorem GlobalTheory.HeckeFamilyMatrices.CosetReps.exists_upper {N l p : ℕ} (hp : p.Prime) (hpN : IsUnit (p : ZMod N)) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = p) (ha : ((M 0 0 : ℤ) : ZMod N) = 1)
    (hc : ((M 1 0 : ℤ) : ZMod N) = 0) (hcl : ((M 1 0 : ℤ) : ZMod l) = 0)
    (hnd : ¬ (((M 0 0 : ℤ) : ZMod p) = 0 ∧ ((M 1 0 : ℤ) : ZMod p) = 0)) :
    ∃ j : ℕ, j < p ∧ ∃ γ : SL(2, ℤ), γ ∈ Lev N l ∧ M = mat γ * !![1, (j : ℤ); 0, (p : ℤ)] := by sorry
