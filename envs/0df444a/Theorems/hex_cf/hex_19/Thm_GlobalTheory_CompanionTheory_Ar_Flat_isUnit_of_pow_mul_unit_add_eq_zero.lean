-- Prove2me | Theorems.hex_cf.hex_19.Thm_GlobalTheory_CompanionTheory_Ar_Flat_isUnit_of_pow_mul_unit_add_eq_zero
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.isUnit_of_pow_mul_unit_add_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:55:26.253427+00:00
-- url     : https://prove2.me/theorems/cf19a1e0-3d4d-594c-914b-9c0c12221338
-- title:
--   Flat: is Unit of pow mul unit add eq zero
-- statement:
--   The Flat construction uses the is Unit of pow mul unit add eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsUnitOfBasicOpenNonemptyOfUniversallyClosed.lean#L24-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsUnitOfBasicOpenNonemptyOfUniversallyClosed.lean#L24-L60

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

theorem GlobalTheory.CompanionTheory.Ar.Flat.isUnit_of_pow_mul_unit_add_eq_zero (X : Scheme.{0}) [ConnectedSpace X]
    (a u b : Γ(X, ⊤)) (m : ℕ) (hu : IsUnit u) (h : a ^ m * (u + a * b) = 0)
    (hne : ((X.basicOpen a : X.Opens) : Set X).Nonempty) : IsUnit a := by sorry
