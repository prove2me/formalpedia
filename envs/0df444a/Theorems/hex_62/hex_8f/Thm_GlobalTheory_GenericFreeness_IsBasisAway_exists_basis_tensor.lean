-- Prove2me | Theorems.hex_62.hex_8f.Thm_GlobalTheory_GenericFreeness_IsBasisAway_exists_basis_tensor
-- name    : GlobalTheory.GenericFreeness.IsBasisAway.exists_basis_tensor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:42:03.232061+00:00
-- url     : https://prove2.me/theorems/628f5e28-7ee6-5edd-ae13-519fa158595d
-- title:
--   Is Basis Away: exists basis tensor
-- statement:
--   The Is Basis Away construction uses the exists basis tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L411-L419
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L411-L419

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

theorem GlobalTheory.GenericFreeness.IsBasisAway.exists_basis_tensor {a : R} {s : Set M}
    (h : IsBasisAway a (⊥ : Submodule R M) ⊤ s) (R' : Type*) [CommRing R'] [Algebra R R']
    (ha : IsUnit (algebraMap R R' a)) : Nonempty (Module.Basis s R' (R' ⊗[R] M)) := by sorry
