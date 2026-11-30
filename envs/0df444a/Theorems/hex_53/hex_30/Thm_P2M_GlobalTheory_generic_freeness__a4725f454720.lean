-- Prove2me | Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
-- name    : P2M_GlobalTheory_generic_freeness__a4725f454720
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T06:34:30.908439+00:00
-- url     : https://prove2.me/theorems/5330932a-7e37-43b4-b712-055189570e41
-- title:
--   P2 M Global Theory generic freeness  a4725f454720: P2 M Global Theory generic freeness  a4725f454720
-- statement:
--   The P2 M Global Theory generic freeness  a4725f454720 construction uses the P2 M Global Theory generic freeness  a4725f454720 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L630-L649
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L630-L649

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

theorem P2M_GlobalTheory_generic_freeness__a4725f454720.{u, v} (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R] :
    (∀ (M : Type v) [AddCommGroup M] [Module R M] (F : ℕ → Submodule R M), Monotone F →
      ⨆ d, F d = ⊤ → Module.Free R (F 0) →
      (∀ d, Module.Free R (F (d + 1) ⧸ (F d).submoduleOf (F (d + 1)))) → Module.Free R M) ∧
    (∀ (S : Type v) [CommRing S] [Algebra R S] [Algebra.FiniteType R S] (M : Type v)
      [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M] [Module.Finite S M],
      ∃ a : R, a ≠ 0 ∧ Module.Free (Localization.Away a) (LocalizedModule.Away a M)) ∧
    (∀ (A₀ A : Type v) [CommRing A₀] [Algebra R A₀] [Algebra.FiniteType R A₀]
      [CommRing A] [Algebra R A] [Algebra.FiniteType R A] (φ : A₀ →ₐ[R] A),
      (∃ a : R, a ≠ 0 ∧ Module.Free (Localization.Away a)
        (LocalizedModule.Away a (A ⧸ LinearMap.range φ.toLinearMap))) ∧
      ∀ D : Set (PrimeSpectrum R), Dense D →
        (∀ x ∈ D, Function.Surjective (Algebra.TensorProduct.map
          (AlgHom.id x.asIdeal.ResidueField x.asIdeal.ResidueField) φ)) →
        ∃ a : R, a ≠ 0 ∧
          Function.Surjective (Localization.awayMap (φ : A₀ →+* A) (algebraMap R A₀ a))) := by sorry

alias «GlobalTheory».«generic_freeness».«» := P2M_GlobalTheory_generic_freeness__a4725f454720
