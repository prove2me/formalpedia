-- Prove2me | Theorems.hex_65.hex_7f.Thm_RMT_lieb_inequality_random_matrices_hdp_of_liebTraceFunction_integral_le
-- name    : RMT.lieb_inequality_random_matrices_hdp_of_liebTraceFunction_integral_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:27:02.504082+00:00
-- url     : https://prove2.me/theorems/657f44b2-3c95-5b59-b898-c5ebcdbce4e3
-- title:
--   RMT: lieb inequality random matrices hdp of lieb Trace Function integral le
-- statement:
--   Reduction of HDP Lemma 5.4.9 to the Jensen inequality for the Lieb trace function.
--
--   The hypothesis `h_lieb_jensen` is exactly the inequality obtained by applying Jensen to the
--   concave function `Matrix.liebTraceFunction H` and the random positive-definite matrix `exp ∘ Z`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Lieb.lean#L240-L255
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Lieb.lean#L240-L255

import Definitions.hex_36.hex_b1.Def_SLT_MatrixInfra_MatCalc
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
set_option autoImplicit false
open MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator
open scoped Topology
open NormedSpace
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
variable {n : Type*}
variable [Fintype n]
variable [DecidableEq n]

theorem RMT.lieb_inequality_random_matrices_hdp_of_liebTraceFunction_integral_le
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : Matrix n n ℝ) (Z : Ω → Matrix n n ℝ)
    (hZ_symm : ∀ᵐ ω ∂μ, (Z ω).IsHermitian)
    (h_lieb_jensen :
      ∫ ω, Matrix.liebTraceFunction H (exp (Z ω)) ∂μ ≤
        Matrix.liebTraceFunction H (∫ ω, exp (Z ω) ∂μ)) :
    ∫ ω, Matrix.trace (exp (H + Z ω)) ∂μ ≤
      Matrix.trace (exp (H + CFC.log (∫ ω, exp (Z ω) ∂μ))) := by sorry
