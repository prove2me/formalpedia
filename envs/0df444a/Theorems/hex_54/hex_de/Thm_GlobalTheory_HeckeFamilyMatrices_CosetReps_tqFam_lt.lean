-- Prove2me | Theorems.hex_54.hex_de.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_tqFam_lt
-- name    : GlobalTheory.HeckeFamilyMatrices.CosetReps.tqFam_lt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:07:40.280885+00:00
-- url     : https://prove2.me/theorems/54ded42a-06c6-54e3-8c3f-93419ee3b36b
-- title:
--   Coset Reps: tq Fam lt
-- statement:
--   The Coset Reps construction uses the tq Fam lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeDoubleCosetRepsGammaOneGammaZeroLevel.lean#L222-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeDoubleCosetRepsGammaOneGammaZeroLevel.lean#L222-L223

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

theorem GlobalTheory.HeckeFamilyMatrices.CosetReps.tqFam_lt {q : ℕ} (σ : SL(2, ℤ)) (i : Fin (q + 1)) (hi : (i : ℕ) < q) :
    tqFam q σ i = !![1, ((i : ℕ) : ℤ); 0, (q : ℤ)] := by sorry
