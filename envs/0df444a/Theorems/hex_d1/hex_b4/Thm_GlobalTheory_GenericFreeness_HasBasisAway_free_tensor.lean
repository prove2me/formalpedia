-- Prove2me | Theorems.hex_d1.hex_b4.Thm_GlobalTheory_GenericFreeness_HasBasisAway_free_tensor
-- name    : GlobalTheory.GenericFreeness.HasBasisAway.free_tensor
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:48:11.181451+00:00
-- url     : https://prove2.me/theorems/d1b47b43-163c-5bb3-948e-417e24829c41
-- title:
--   Has Basis Away: free tensor
-- statement:
--   The Has Basis Away construction uses the free tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L421-L426
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L421-L426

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

theorem GlobalTheory.GenericFreeness.HasBasisAway.free_tensor {a : R} (h : HasBasisAway a (⊥ : Submodule R M) ⊤)
    (R' : Type*) [CommRing R'] [Algebra R R'] (ha : IsUnit (algebraMap R R' a)) :
    Module.Free R' (R' ⊗[R] M) := by sorry
