-- Prove2me | Theorems.hex_85.hex_e3.Thm_GlobalTheory_T_gaussian_polynomial_density
-- name    : GlobalTheory.T.gaussian_polynomial_density
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:27:34.37346+00:00
-- url     : https://prove2.me/theorems/85e35f0d-121a-4670-9fc7-a504c857d81e
-- title:
--   T: gaussian polynomial density
-- statement:
--   The T construction uses the gaussian polynomial density property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussianPolynomialDensityStatement.lean#L6-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussianPolynomialDensityStatement.lean#L6-L14

import Mathlib
import Definitions.hex_c8.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianPolynomialDensity
import Mathlib
import Definitions.hex_a7.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianPolynomialDensityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open SchwartzMap
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.gaussian_polynomial_density : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (Q : V →ₗ[ℝ] V →ₗ[ℝ] ℂ) (c : ℝ), 0 < c → (∀ x, c * ‖x‖ ^ 2 ≤ (Q x x).re) →
    ∀ g : SchwartzMap V ℂ, (∀ x, g x = Complex.exp (-(Q x x))) →
    ∀ N : Submodule ℂ (SchwartzMap V ℂ),
    (∀ (j : ℕ) (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => V) ℂ),
      ∃ f ∈ N, ∀ x, f x = M (fun _ => x) * g x) →
    ∀ (ψ : SchwartzMap V ℂ) (A ρ : ℝ), (∀ (j : ℕ) (y : V), ‖iteratedFDeriv ℝ j ψ y‖ ≤ A * ρ ^ j) →
    ∀ F : SchwartzMap V ℂ, (∀ x, F x = ψ x * g x) → F ∈ N.topologicalClosure := by sorry
