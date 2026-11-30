-- Prove2me | Theorems.hex_9e.hex_84.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_diam_facts
-- name    : GlobalTheory.HeckeFamilyMatrices.CosetReps.diam_facts
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:07:10.968442+00:00
-- url     : https://prove2.me/theorems/9e8413d2-18fd-5a2c-a38e-10ce3dd1d0a0
-- title:
--   Coset Reps: diam facts
-- statement:
--   The Coset Reps construction uses the diam facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeDoubleCosetRepsGammaOneGammaZeroLevel.lean#L153-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeDoubleCosetRepsGammaOneGammaZeroLevel.lean#L153-L162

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

theorem GlobalTheory.HeckeFamilyMatrices.CosetReps.diam_facts {N l : ℕ} {d : ZMod N} {σ : SL(2, ℤ)} (hσ : IsDiam N l d σ) :
    ((mat σ 1 0 : ℤ) : ZMod N) = 0 ∧ ((mat σ 1 0 : ℤ) : ZMod l) = 0 ∧ ((mat σ 1 1 : ℤ) : ZMod N) = d ∧
      ((mat σ 0 0 : ℤ) : ZMod N) * d = 1 := by sorry
