-- Prove2me | Theorems.hex_7a.hex_e8.Thm_GlobalTheory_GenericFreeness_hasBasisAway_of_free
-- name    : GlobalTheory.GenericFreeness.hasBasisAway_of_free
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:42:08.301393+00:00
-- url     : https://prove2.me/theorems/7ae81898-82f4-53b2-af6e-048ff245547e
-- title:
--   Generic Freeness: has Basis Away of free
-- statement:
--   The Generic Freeness construction uses the has Basis Away of free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L130-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L130-L135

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

theorem GlobalTheory.GenericFreeness.hasBasisAway_of_free [Module.Free R M] (a : R) :
    HasBasisAway a (⊥ : Submodule R M) ⊤ := by sorry
