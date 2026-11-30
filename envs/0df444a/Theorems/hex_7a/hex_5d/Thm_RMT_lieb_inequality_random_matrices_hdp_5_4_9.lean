-- Prove2me | Theorems.hex_7a.hex_5d.Thm_RMT_lieb_inequality_random_matrices_hdp_5_4_9
-- name    : RMT.lieb_inequality_random_matrices_hdp_5_4_9
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:38:31.110159+00:00
-- url     : https://prove2.me/theorems/7a5dc043-be12-5714-93b0-af34348aaad6
-- title:
--   RMT: lieb inequality random matrices hdp 5 4 9
-- statement:
--   HDP Lemma 5.4.9, Lieb inequality for random matrices.
--
--   If `H` is fixed symmetric and `Z` is a random symmetric matrix, then
--
--   `E tr exp(H + Z) ≤ tr exp(H + log(E exp Z))`.
--
--   The integrability hypotheses make the two Bochner integrals in the formal statement non-junk.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Lieb.lean#L328-L338
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Lieb.lean#L328-L338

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

theorem RMT.lieb_inequality_random_matrices_hdp_5_4_9
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : Matrix n n ℝ) (Z : Ω → Matrix n n ℝ)
    (hH : H.IsHermitian)
    (hZ_symm : ∀ᵐ ω ∂μ, (Z ω).IsHermitian)
    (h_trace_integrable : Integrable (fun ω => Matrix.trace (exp (H + Z ω))) μ)
    (h_exp_integrable : Integrable (fun ω => exp (Z ω)) μ) :
    ∫ ω, Matrix.trace (exp (H + Z ω)) ∂μ ≤
      Matrix.trace (exp (H + CFC.log (∫ ω, exp (Z ω) ∂μ))) := by sorry
