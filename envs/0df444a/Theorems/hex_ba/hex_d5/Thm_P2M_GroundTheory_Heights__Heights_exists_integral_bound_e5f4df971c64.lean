-- Prove2me | Theorems.hex_ba.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_exists_integral_bound_e5f4df971c64
-- name    : P2M_GroundTheory_Heights__Heights_exists_integral_bound_e5f4df971c64
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:55:54.907965+00:00
-- url     : https://prove2.me/theorems/bad5fd11-14fe-43f8-acba-af98d7d7ff90
-- title:
--   P2 M Ground Theory Heights  Heights exists integral bound e5f4df971c64: P2 M Ground Theory Heights  Heights exists integral bound e5f4df971c64
-- statement:
--   The P2 M Ground Theory Heights  Heights exists integral bound e5f4df971c64 construction uses the P2 M Ground Theory Heights  Heights exists integral bound e5f4df971c64 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/DenseIntegral.lean#L100-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/DenseIntegral.lean#L100-L180

import Mathlib
import Definitions.hex_d1.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_DenseIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_exists_integral_bound_e5f4df971c64 {B : Type*} [CommRing B] [Algebra ℚ B] {s : ℕ}
    (g0 : MvPolynomial (Fin s) ℚ →ₐ[ℚ] B) (hint : g0.IsIntegral) (b : B) :
    ∃ (δ : ℕ) (R : ℝ), 0 < δ ∧ 1 ≤ R ∧ ∀ ψ : B →ₐ[ℚ] AlgebraicClosure ℚ,
      (∀ j, ∃ N : ℕ, 0 < N ∧ ψ (g0 (MvPolynomial.X j)) ^ N = 1) →
      IsIntegral ℤ ((δ : AlgebraicClosure ℚ) * ψ b) ∧ ∀ σ : AlgebraicClosure ℚ →+* ℂ, ‖σ (ψ b)‖ ≤ R := by sorry

alias «GroundTheory».«Heights₂».«Heights».«exists_integral_bound» := P2M_GroundTheory_Heights__Heights_exists_integral_bound_e5f4df971c64
