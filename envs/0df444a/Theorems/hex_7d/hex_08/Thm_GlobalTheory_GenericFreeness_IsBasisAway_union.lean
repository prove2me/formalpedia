-- Prove2me | Theorems.hex_7d.hex_08.Thm_GlobalTheory_GenericFreeness_IsBasisAway_union
-- name    : GlobalTheory.GenericFreeness.IsBasisAway.union
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:49:44.011662+00:00
-- url     : https://prove2.me/theorems/7d086729-224f-4443-b88b-0aa880f17fab
-- title:
--   Is Basis Away: union
-- statement:
--   The Is Basis Away construction uses the union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L34-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L34-L54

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

theorem GlobalTheory.GenericFreeness.IsBasisAway.union {a : R} {P Q U : Submodule R M} {s t : Set M} (hPQ : P ≤ Q)
    (hQU : Q ≤ U) (hs : IsBasisAway a P Q s) (ht : IsBasisAway a Q U t) :
    IsBasisAway a P U (s ∪ t) := by sorry
