-- Prove2me | Theorems.hex_4f.hex_84.Thm_GlobalTheory_GenericFreeness_HasBasisAway_exists_pow_smul_eq_zero
-- name    : GlobalTheory.GenericFreeness.HasBasisAway.exists_pow_smul_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:48:08.13716+00:00
-- url     : https://prove2.me/theorems/4f846538-ffe4-520b-bc39-35211f19daf9
-- title:
--   Has Basis Away: exists pow smul eq zero
-- statement:
--   The Has Basis Away construction uses the exists pow smul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L428-L435
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L428-L435

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Submodule TensorProduct
open GlobalTheory
open GlobalTheory.GenericFreeness
variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

theorem GlobalTheory.GenericFreeness.HasBasisAway.exists_pow_smul_eq_zero {a : R} (h : HasBasisAway a (⊥ : Submodule R M) ⊤)
    (R' : Type*) [CommRing R'] [Nontrivial R'] [Algebra R R'] (ha : IsUnit (algebraMap R R' a))
    [Subsingleton (R' ⊗[R] M)] (m : M) : ∃ n : ℕ, a ^ n • m = 0 := by sorry
