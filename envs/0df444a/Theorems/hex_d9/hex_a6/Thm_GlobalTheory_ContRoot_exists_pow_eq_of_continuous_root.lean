-- Prove2me | Theorems.hex_d9.hex_a6.Thm_GlobalTheory_ContRoot_exists_pow_eq_of_continuous_root
-- name    : GlobalTheory.ContRoot.exists_pow_eq_of_continuous_root
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:23:00.054134+00:00
-- url     : https://prove2.me/theorems/d9a64882-a6ac-58bd-948e-d376e1fb8b32
-- title:
--   Cont Root: exists pow eq of continuous root
-- statement:
--   The Cont Root construction uses the exists pow eq of continuous root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPowEqUnitOfContinuousComplexRoot.lean#L32-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPowEqUnitOfContinuousComplexRoot.lean#L32-L86

import Mathlib
import Definitions.hex_7a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaFrameValueEqUnitSmoothConnectedBase
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_b6.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPowEqUnitOfContinuousComplexRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.ContRoot
open GlobalTheory.AffinePoints

theorem GlobalTheory.ContRoot.exists_pow_eq_of_continuous_root : ∀ (B : Type) [CommRing B] [IsDomain B] [Algebra ℂ B] [Algebra.Smooth ℂ B] (n : ℕ) (u : Bˣ) (ρ : (B →ₐ[ℂ] ℂ) → ℂ), 0 < n → (∀ (m : ℕ) (V : Set (Fin m → ℂ)) (s : (Fin m → ℂ) → (B →ₐ[ℂ] ℂ)), IsOpen V → (∀ a : B, DifferentiableOn ℂ (fun p => s p a) V) → ContinuousOn (fun p => ρ (s p)) V) → (∀ ψ : B →ₐ[ℂ] ℂ, ρ ψ ^ n = ψ (u : B)) → ∃ b : B, b ^ n = u := by sorry
