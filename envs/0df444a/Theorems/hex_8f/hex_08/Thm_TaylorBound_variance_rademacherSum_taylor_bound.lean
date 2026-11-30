-- Prove2me | Theorems.hex_8f.hex_08.Thm_TaylorBound_variance_rademacherSum_taylor_bound
-- name    : TaylorBound.variance_rademacherSum_taylor_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:06:15.074899+00:00
-- url     : https://prove2.me/theorems/8f08c221-a354-52aa-b3ef-24b521b0b09a
-- title:
--   Taylor Bound: variance rademacher Sum taylor bound
-- statement:
--   **Main Theorem**: The variance bound using Taylor expansion analysis.
--
--   For `f ∈ C_c²(ℝ)`, K = sup|f''|, and the normalized Rademacher sum Sₙ:
--     Var(f(Sₙ)) ≤ E[f'(Sₙ)²] + (4K/√n)·E[|f'(Sₙ)|] + 4K²/n
--
--   This follows the structure from the documentation. The constants (4 instead of 2)
--   are slightly different due to the MVT-based approach used in the proof.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/TaylorBound.lean#L641-L769
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/TaylorBound.lean#L641-L769

import Definitions.hex_99.hex_42.Def_SLT_GaussianPoincare_EfronSteinApp
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function
open scoped ENNReal Topology
open TaylorBound
open EfronSteinApp RademacherApprox
variable (n : ℕ) [NeZero n]

theorem TaylorBound.variance_rademacherSum_taylor_bound {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    variance (fun x : RademacherSpace n => f (rademacherSumProd n x)) (rademacherProductMeasure n) ≤
    ∫ x, (deriv f (rademacherSumProd n x))^2 ∂(rademacherProductMeasure n) +
    4 * secondDerivBound f hf / Real.sqrt n *
      ∫ x, |deriv f (rademacherSumProd n x)| ∂(rademacherProductMeasure n) +
    4 * (secondDerivBound f hf)^2 / n := by sorry
