-- Prove2me | Theorems.hex_63.hex_54.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_diag_mem
-- name    : GlobalTheory.HeckeFamilyMatrices.CosetReps.diag_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:08:08.257069+00:00
-- url     : https://prove2.me/theorems/63549ad1-82db-556b-b9ce-1d15193aec73
-- title:
--   Coset Reps: diag mem
-- statement:
--   The Coset Reps construction uses the diag mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeDoubleCosetRepsGammaOneGammaZeroLevel.lean#L244-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeDoubleCosetRepsGammaOneGammaZeroLevel.lean#L244-L296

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

theorem GlobalTheory.HeckeFamilyMatrices.CosetReps.diag_mem {N l q : ℕ} (hq : q.Prime) (hqNl : ¬ q ∣ N * l) (hqN : IsUnit (q : ZMod N))
    (σ : SL(2, ℤ)) (hσ : IsDiam N l (q : ZMod N) σ) :
    ∃ γ₁ γ₂ : Lev N l, mat σ * dg q 1 = mat γ₁ * dg 1 q * mat γ₂ := by sorry
