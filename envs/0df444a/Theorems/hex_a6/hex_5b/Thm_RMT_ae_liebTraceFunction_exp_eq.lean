-- Prove2me | Theorems.hex_a6.hex_5b.Thm_RMT_ae_liebTraceFunction_exp_eq
-- name    : RMT.ae_liebTraceFunction_exp_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:26:35.869618+00:00
-- url     : https://prove2.me/theorems/a65b200e-213d-53a2-8528-ca756d477ddb
-- title:
--   RMT: ae lieb Trace Function exp eq
-- statement:
--   If `Z` is Hermitian a.e., the integrand in HDP Lemma 5.4.9 is a.e. the Lieb trace function
--   evaluated at `exp Z`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Lieb.lean#L224-L230
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Lieb.lean#L224-L230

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

theorem RMT.ae_liebTraceFunction_exp_eq
    {μ : Measure Ω} (H : Matrix n n ℝ) {Z : Ω → Matrix n n ℝ}
    (hZ_symm : ∀ᵐ ω ∂μ, (Z ω).IsHermitian) :
    ∀ᵐ ω ∂μ,
      Matrix.liebTraceFunction H (exp (Z ω)) = Matrix.trace (exp (H + Z ω)) := by sorry
