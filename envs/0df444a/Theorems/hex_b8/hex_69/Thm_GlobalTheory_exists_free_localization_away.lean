-- Prove2me | Theorems.hex_b8.hex_69.Thm_GlobalTheory_exists_free_localization_away
-- name    : GlobalTheory.exists_free_localization_away
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:14:50.281476+00:00
-- url     : https://prove2.me/theorems/b8692c06-c5e9-52db-bf0d-caceee9d94a3
-- title:
--   Global Theory: exists free localization away
-- statement:
--   The Global Theory construction uses the exists free localization away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L536-L543
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L536-L543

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

theorem GlobalTheory.exists_free_localization_away (S : Type*) [CommRing S] [Algebra R S]
    [Algebra.FiniteType R S] :
    ∃ a : R, a ≠ 0 ∧ Module.Free (Localization.Away a)
      (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers a))) := by sorry
