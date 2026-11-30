-- Prove2me | Theorems.hex_7a.hex_9d.Thm_GlobalTheory_GenericFreeness_exists_hasBasisAway_of_finite
-- name    : GlobalTheory.GenericFreeness.exists_hasBasisAway_of_finite
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:47:59.498474+00:00
-- url     : https://prove2.me/theorems/7a9d69df-4e9f-5bd3-9b58-ab430cea5c58
-- title:
--   Generic Freeness: exists has Basis Away of finite
-- statement:
--   The Generic Freeness construction uses the exists has Basis Away of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L186-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L186-L204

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
  {X : Type*} [AddCommGroup X] [Module R X]

theorem GlobalTheory.GenericFreeness.exists_hasBasisAway_of_finite [IsDomain R] [Module.Finite R M] :
    ∃ a : R, a ≠ 0 ∧ HasBasisAway a (⊥ : Submodule R M) ⊤ := by sorry
