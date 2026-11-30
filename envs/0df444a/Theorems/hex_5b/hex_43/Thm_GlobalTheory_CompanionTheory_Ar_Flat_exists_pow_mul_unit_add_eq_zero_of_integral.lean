-- Prove2me | Theorems.hex_5b.hex_43.Thm_GlobalTheory_CompanionTheory_Ar_Flat_exists_pow_mul_unit_add_eq_zero_of_integral
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.exists_pow_mul_unit_add_eq_zero_of_integral
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:46:23.153185+00:00
-- url     : https://prove2.me/theorems/5b43b48c-a0fa-4ade-a514-12ac916622cd
-- title:
--   Flat: exists pow mul unit add eq zero of integral
-- statement:
--   The Flat construction uses the exists pow mul unit add eq zero of integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsUnitOfBasicOpenNonemptyOfUniversallyClosed.lean#L7-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsUnitOfBasicOpenNonemptyOfUniversallyClosed.lean#L7-L22

import Mathlib
import Definitions.hex_de.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitOfBasicOpenNonemptyOfUniversallyClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.exists_pow_mul_unit_add_eq_zero_of_integral {K A : Type*} [Field K] [CommRing A]
    (φ : K →+* A) (a : A) (ha : φ.IsIntegralElem a) :
    ∃ (m : ℕ) (u b : A), IsUnit u ∧ a ^ m * (u + a * b) = 0 := by sorry
