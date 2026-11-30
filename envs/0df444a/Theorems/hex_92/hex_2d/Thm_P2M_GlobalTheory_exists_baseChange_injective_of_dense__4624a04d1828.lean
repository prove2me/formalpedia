-- Prove2me | Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
-- name    : P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:22:23.263184+00:00
-- url     : https://prove2.me/theorems/922d2d5b-cf6e-5d0a-9dd6-2232595251b3
-- title:
--   P2 M Global Theory exists base Change injective of dense  4624a04d1828: P2 M Global Theory exists base Change injective of dense  4624a04d1828
-- statement:
--   The P2 M Global Theory exists base Change injective of dense  4624a04d1828 construction uses the P2 M Global Theory exists base Change injective of dense  4624a04d1828 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsPowSmulKerEqZeroOfDense.lean#L94-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsPowSmulKerEqZeroOfDense.lean#L94-L113

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
import Definitions.hex_fb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPowSmulKerEqZeroOfDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open TensorProduct
open GlobalTheory
open GenericFreeness
variable {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
  {A₀ : Type*} [CommRing A₀] [Algebra R A₀] [Algebra.FiniteType R A₀]
  {A : Type*} [CommRing A] [Algebra R A] (φ : A₀ →ₐ[R] A)

theorem P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828.{w} {D : Set (PrimeSpectrum R)} (hD : Dense D)
    (h : ∀ x ∈ D, Function.Injective (Algebra.TensorProduct.map
      (AlgHom.id R x.asIdeal.ResidueField) φ)) :
    ∃ a : R, a ≠ 0 ∧ ∀ (R' : Type w) [CommRing R'] [Algebra R R'] [Module.Flat R R'],
      IsUnit (algebraMap R R' a) →
        Function.Injective (Algebra.TensorProduct.map (AlgHom.id R R') φ) := by sorry

alias «GlobalTheory».«exists_baseChange_injective_of_dense».«» := P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
