-- Prove2me | Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
-- name    : GlobalTheory.GenericFreeness.HasBasisAway.comap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T05:47:34.598353+00:00
-- url     : https://prove2.me/theorems/6e97f45b-9b9e-45b9-a58a-c526ab1061ae
-- title:
--   Has Basis Away: comap
-- statement:
--   The Has Basis Away construction uses the comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L99-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L99-L119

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

theorem GlobalTheory.GenericFreeness.HasBasisAway.comap {a : R} (π : X →ₗ[R] M) (hπ : Function.Surjective π)
    (h : HasBasisAway a (⊥ : Submodule R M) ⊤) : HasBasisAway a (LinearMap.ker π) ⊤ := by sorry
