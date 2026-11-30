-- Prove2me | Theorems.hex_65.hex_4e.Thm_GlobalTheory_exists_forall_dvd_free_away
-- name    : GlobalTheory.exists_forall_dvd_free_away
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:33:09.147508+00:00
-- url     : https://prove2.me/theorems/654e0a5a-7839-5c42-beeb-6fafb6bea6a0
-- title:
--   Global Theory: exists forall dvd free away
-- statement:
--   The Global Theory construction uses the exists forall dvd free away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L513-L519
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L513-L519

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
open GenericFreeness
variable (R : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R]

theorem GlobalTheory.exists_forall_dvd_free_away (S : Type*) [CommRing S] [Algebra R S]
    [Algebra.FiniteType R S] (M : Type*) [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M] [Module.Finite S M] :
    ∃ a : R, a ≠ 0 ∧
      ∀ b, a ∣ b → Module.Free (Localization.Away b) (LocalizedModule.Away b M) := by sorry
