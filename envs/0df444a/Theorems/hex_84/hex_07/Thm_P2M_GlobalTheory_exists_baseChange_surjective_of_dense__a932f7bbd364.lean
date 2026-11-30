-- Prove2me | Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
-- name    : P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T06:35:10.522175+00:00
-- url     : https://prove2.me/theorems/8407f5d6-6ebb-4b16-9d18-6bc94fdfa00f
-- title:
--   P2 M Global Theory exists base Change surjective of dense  a932f7bbd364: P2 M Global Theory exists base Change surjective of dense  a932f7bbd364
-- statement:
--   The P2 M Global Theory exists base Change surjective of dense  a932f7bbd364 construction uses the P2 M Global Theory exists base Change surjective of dense  a932f7bbd364 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L608-L626
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L608-L626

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

theorem P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364.{w} {D : Set (PrimeSpectrum R)} (hD : Dense D)
    (h : ∀ x ∈ D, Function.Surjective (Algebra.TensorProduct.map
      (AlgHom.id x.asIdeal.ResidueField x.asIdeal.ResidueField) φ)) :
    ∃ a : R, a ≠ 0 ∧ ∀ (R' : Type w) [CommRing R'] [Algebra R R'],
      IsUnit (algebraMap R R' a) →
        Function.Surjective (Algebra.TensorProduct.map (AlgHom.id R' R') φ) := by sorry

alias «GlobalTheory».«exists_baseChange_surjective_of_dense».«» := P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
