-- Prove2me | Theorems.hex_d2.hex_24.Thm_GlobalTheory_GenericFreeness_IsBasisAway_linearIndepOn
-- name    : GlobalTheory.GenericFreeness.IsBasisAway.linearIndepOn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T06:35:22.890578+00:00
-- url     : https://prove2.me/theorems/d224861b-f06e-4065-ab74-4eeee2377519
-- title:
--   Is Basis Away: linear Indep On
-- statement:
--   The Is Basis Away construction uses the linear Indep On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L126-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L126-L128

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

theorem GlobalTheory.GenericFreeness.IsBasisAway.linearIndepOn {a : R} {s : Set M}
    (h : IsBasisAway a (⊥ : Submodule R M) ⊤ s) : LinearIndepOn R id s := by sorry
