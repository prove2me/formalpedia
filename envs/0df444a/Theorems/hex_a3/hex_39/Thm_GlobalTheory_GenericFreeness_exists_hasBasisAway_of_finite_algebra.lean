-- Prove2me | Theorems.hex_a3.hex_39.Thm_GlobalTheory_GenericFreeness_exists_hasBasisAway_of_finite_algebra
-- name    : GlobalTheory.GenericFreeness.exists_hasBasisAway_of_finite_algebra
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:47:59.764159+00:00
-- url     : https://prove2.me/theorems/a33914ca-c265-58c5-8492-7bd76991de6e
-- title:
--   Generic Freeness: exists has Basis Away of finite algebra
-- statement:
--   The Generic Freeness construction uses the exists has Basis Away of finite algebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L393-L397
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L393-L397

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
universe u v
variable (R : Type*) [CommRing R] [IsDomain R] (A : Type*) [CommRing A] [Algebra R A]
variable {R A}

theorem GlobalTheory.GenericFreeness.exists_hasBasisAway_of_finite_algebra [Module.Finite R A]
    (M : Type v) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [Module.Finite A M] : ∃ a : R, a ≠ 0 ∧ HasBasisAway a (⊥ : Submodule R M) ⊤ := by sorry
