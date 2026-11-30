-- Prove2me | Theorems.hex_6e.hex_e9.Thm_GlobalTheory_GenericFreeness_HasBasisAway_of_dvd
-- name    : GlobalTheory.GenericFreeness.HasBasisAway.of_dvd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T05:47:06.280859+00:00
-- url     : https://prove2.me/theorems/6ee9a079-72ed-5be6-b8d5-4d6af801d535
-- title:
--   Has Basis Away: of dvd
-- statement:
--   The Has Basis Away construction uses the of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L20-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L20-L28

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

theorem GlobalTheory.GenericFreeness.HasBasisAway.of_dvd {a b : R} {P Q : Submodule R M} (h : HasBasisAway a P Q)
    (hab : a ∣ b) : HasBasisAway b P Q := by sorry
