-- Prove2me | Theorems.hex_58.hex_81.Thm_GlobalTheory_Poinc_Bdd_sq_le_of_forall_nonneg
-- name    : GlobalTheory.Poinc.Bdd.sq_le_of_forall_nonneg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T12:56:17.756055+00:00
-- url     : https://prove2.me/theorems/58814a80-4d94-51c6-888a-4d392812954a
-- title:
--   Bdd: sq le of forall nonneg
-- statement:
--   The Bdd construction uses the sq le of forall nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SqLeOfForallNonneg.lean#L10-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SqLeOfForallNonneg.lean#L10-L23

import Mathlib
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_80.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SqLeOfForallNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.Poinc
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Bdd

theorem GlobalTheory.Poinc.Bdd.sq_le_of_forall_nonneg {A B D : ℤ} (h : ∀ s t : ℤ, 0 ≤ s * s * A + 2 * (s * t) * B + t * t * D) :
    B * B ≤ A * D := by sorry
