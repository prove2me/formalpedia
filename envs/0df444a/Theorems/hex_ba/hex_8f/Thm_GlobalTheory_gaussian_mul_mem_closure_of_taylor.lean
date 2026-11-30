-- Prove2me | Theorems.hex_ba.hex_8f.Thm_GlobalTheory_gaussian_mul_mem_closure_of_taylor
-- name    : GlobalTheory.gaussian_mul_mem_closure_of_taylor
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:27:02.712127+00:00
-- url     : https://prove2.me/theorems/ba8f596a-c053-4f04-95c9-bb95ad5ae12f
-- title:
--   Global Theory: gaussian mul mem closure of taylor
-- statement:
--   The Global Theory construction uses the gaussian mul mem closure of taylor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussianPolynomialDensity.lean#L11-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussianPolynomialDensity.lean#L11-L60

import Mathlib
import Definitions.hex_27.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTendstoOfPointwiseUniformBoundsStatement
import Definitions.hex_a4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTaylorSeriesConvergesStatement
import Definitions.hex_d2.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTaylorPartialSumDerivBoundStatement
import Definitions.hex_af.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianQuadraticFormSchwartzBoundsStatement
import Definitions.hex_c8.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianPolynomialDensity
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
open GlobalTheory

theorem GlobalTheory.gaussian_mul_mem_closure_of_taylor : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (Q : V →ₗ[ℝ] V →ₗ[ℝ] ℂ) (c : ℝ), 0 < c → (∀ x, c * ‖x‖ ^ 2 ≤ (Q x x).re) →
    ∀ g : SchwartzMap V ℂ, (∀ x, g x = Complex.exp (-(Q x x))) →
    ∀ N : Submodule ℂ (SchwartzMap V ℂ),
    (∀ (j : ℕ) (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => V) ℂ),
      ∃ f ∈ N, ∀ x, f x = M (fun _ => x) * g x) →
    ∀ (ψ : SchwartzMap V ℂ) (A ρ : ℝ), (∀ (j : ℕ) (y : V), ‖iteratedFDeriv ℝ j ψ y‖ ≤ A * ρ ^ j) →
    ∀ F : SchwartzMap V ℂ, (∀ x, F x = ψ x * g x) → F ∈ N.topologicalClosure := by sorry
