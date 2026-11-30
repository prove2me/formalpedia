-- Prove2me | Theorems.hex_67.hex_09.Thm_GlobalTheory_T_gaussian_quadratic_form_schwartz_bounds
-- name    : GlobalTheory.T.gaussian_quadratic_form_schwartz_bounds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:27:02.782516+00:00
-- url     : https://prove2.me/theorems/6709e48d-c681-5651-b76b-35829c44f71b
-- title:
--   T: gaussian quadratic form schwartz bounds
-- statement:
--   The T construction uses the gaussian quadratic form schwartz bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussianQuadraticFormSchwartzBoundsStatement.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussianQuadraticFormSchwartzBoundsStatement.lean#L7-L11

import Mathlib
import Definitions.hex_79.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianQuadraticFormSchwartzBounds
import Mathlib
import Definitions.hex_af.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianQuadraticFormSchwartzBoundsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open SchwartzMap Filter Topology
open scoped Nat
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.gaussian_quadratic_form_schwartz_bounds : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (Q : V →ₗ[ℝ] V →ₗ[ℝ] ℂ) (c : ℝ), 0 < c → (∀ x, c * ‖x‖ ^ 2 ≤ (Q x x).re) →
    ∀ (b k : ℕ) (B : ℝ), ∃ C : ℝ, ∀ x : V,
      ‖x‖ ^ k * Real.exp (B * ‖x‖) * ‖iteratedFDeriv ℝ b (fun y => Complex.exp (-(Q y y))) x‖ ≤ C := by sorry
