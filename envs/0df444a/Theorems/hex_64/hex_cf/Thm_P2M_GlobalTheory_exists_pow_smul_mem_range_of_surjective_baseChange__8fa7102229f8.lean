-- Prove2me | Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
-- name    : P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T06:34:48.440122+00:00
-- url     : https://prove2.me/theorems/64cfe1c5-02f2-44ac-b024-1441aec7053d
-- title:
--   P2 M Global Theory exists pow smul mem range of surjective base Change  8fa7102229f8: P2 M Global Theory exists pow smul mem range of surjective base Change  8fa7102229f8
-- statement:
--   The P2 M Global Theory exists pow smul mem range of surjective base Change  8fa7102229f8 construction uses the P2 M Global Theory exists pow smul mem range of surjective base Change  8fa7102229f8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L563-L585
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L563-L585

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
variable {R} {A₀ : Type*} [CommRing A₀] [Algebra R A₀] [Algebra.FiniteType R A₀]
  {A : Type*} [CommRing A] [Algebra R A] [Algebra.FiniteType R A] (φ : A₀ →ₐ[R] A)

theorem P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8.{w}
    (h : ∀ a : R, a ≠ 0 → ∃ (K : Type w) (_ : CommRing K) (_ : Nontrivial K) (_ : Algebra R K),
      IsUnit (algebraMap R K a) ∧
        Function.Surjective (Algebra.TensorProduct.map (AlgHom.id K K) φ)) :
    ∃ a : R, a ≠ 0 ∧ ∀ y : A, ∃ (n : ℕ) (x : A₀), φ x = a ^ n • y := by sorry

alias «GlobalTheory».«exists_pow_smul_mem_range_of_surjective_baseChange».«» := P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
