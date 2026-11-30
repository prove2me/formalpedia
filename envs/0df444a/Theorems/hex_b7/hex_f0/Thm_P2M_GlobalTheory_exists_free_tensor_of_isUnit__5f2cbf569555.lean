-- Prove2me | Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
-- name    : P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T06:34:57.835431+00:00
-- url     : https://prove2.me/theorems/b7f04090-36f2-4cf1-9a71-85267f9970c8
-- title:
--   P2 M Global Theory exists free tensor of is Unit  5f2cbf569555: P2 M Global Theory exists free tensor of is Unit  5f2cbf569555
-- statement:
--   The P2 M Global Theory exists free tensor of is Unit  5f2cbf569555 construction uses the P2 M Global Theory exists free tensor of is Unit  5f2cbf569555 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L528-L534
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L528-L534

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

theorem P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555.{w} (S : Type*) [CommRing S] [Algebra R S]
    [Algebra.FiniteType R S] (M : Type*) [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M] [Module.Finite S M] :
    ∃ a : R, a ≠ 0 ∧ ∀ (R' : Type w) [CommRing R'] [Algebra R R'],
      IsUnit (algebraMap R R' a) → Module.Free R' (R' ⊗[R] M) := by sorry

alias «GlobalTheory».«exists_free_tensor_of_isUnit».«» := P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
