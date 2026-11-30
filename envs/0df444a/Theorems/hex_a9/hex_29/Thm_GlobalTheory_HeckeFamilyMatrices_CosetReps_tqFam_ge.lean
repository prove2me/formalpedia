-- Prove2me | Theorems.hex_a9.hex_29.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_tqFam_ge
-- name    : GlobalTheory.HeckeFamilyMatrices.CosetReps.tqFam_ge
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:07:59.146357+00:00
-- url     : https://prove2.me/theorems/a92908a6-2fd5-49ad-81aa-6c0c4045a5f3
-- title:
--   Coset Reps: tq Fam ge
-- statement:
--   The Coset Reps construction uses the tq Fam ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeDoubleCosetRepsGammaOneGammaZeroLevel.lean#L225-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeDoubleCosetRepsGammaOneGammaZeroLevel.lean#L225-L226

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

theorem GlobalTheory.HeckeFamilyMatrices.CosetReps.tqFam_ge {q : ℕ} (σ : SL(2, ℤ)) (i : Fin (q + 1)) (hi : ¬ (i : ℕ) < q) :
    tqFam q σ i = mat σ * dg q 1 := by sorry
