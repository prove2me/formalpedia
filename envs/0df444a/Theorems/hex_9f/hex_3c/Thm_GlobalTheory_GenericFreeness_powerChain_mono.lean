-- Prove2me | Theorems.hex_9f.hex_3c.Thm_GlobalTheory_GenericFreeness_powerChain_mono
-- name    : GlobalTheory.GenericFreeness.powerChain_mono
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:42:19.115455+00:00
-- url     : https://prove2.me/theorems/9f3c491c-a6d4-4d2d-9760-96cbcea9b944
-- title:
--   Generic Freeness: power Chain mono
-- statement:
--   The Generic Freeness construction uses the power Chain mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L217-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L217-L218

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
variable {R : Type*} [CommRing R] {T : Type*} [CommRing T] [Algebra R T]
  {M : Type*} [AddCommGroup M] [Module R M] [Module T M] [IsScalarTower R T M]

theorem GlobalTheory.GenericFreeness.powerChain_mono (t : Module.End T M) (N : Submodule T M) : Monotone (powerChain t N) := by sorry
