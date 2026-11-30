-- Prove2me | Theorems.hex_5d.hex_24.Thm_GlobalTheory_schwartz_gaussian_of_fderiv_eq_linear_mul
-- name    : GlobalTheory.schwartz_gaussian_of_fderiv_eq_linear_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:35:20.154359+00:00
-- url     : https://prove2.me/theorems/5d24d031-c5ed-4b0b-bcea-fe31f8c47a8d
-- title:
--   Global Theory: schwartz gaussian of fderiv eq linear mul
-- statement:
--   The Global Theory construction uses the schwartz gaussian of fderiv eq linear mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzLogDerivativeGaussian.lean#L40-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzLogDerivativeGaussian.lean#L40-L98

import Mathlib
import Definitions.hex_86.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzLogDerivativeGaussian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.schwartz_gaussian_of_fderiv_eq_linear_mul {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (f : SchwartzMap V ℂ) (hf : f ≠ 0)
    (P : V → V →ₗ[ℝ] ℂ) (hP : ∀ x α, fderiv ℝ (⇑f) x α = P α x * f x) :
    ∃ (Q : V →ₗ[ℝ] V →ₗ[ℝ] ℂ) (z : ℂ), (∀ x, x ≠ 0 → 0 < (Q x x).re) ∧
      ∀ x, f x = z * Complex.exp (-(Q x x)) := by sorry
