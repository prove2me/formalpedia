-- Prove2me | Theorems.hex_7a.hex_d1.Thm_RMT_integral_exp_mem_positiveDefiniteSymmetricMatrices
-- name    : RMT.integral_exp_mem_positiveDefiniteSymmetricMatrices
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:27:07.23936+00:00
-- url     : https://prove2.me/theorems/7ad15a2b-83b4-5283-9e96-0955dfa23b8b
-- title:
--   RMT: integral exp mem positive Definite Symmetric Matrices
-- statement:
--   If `Z` is Hermitian a.e., then `E exp Z` lies in the positive-definite domain.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Lieb.lean#L213-L218
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Lieb.lean#L213-L218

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

theorem RMT.integral_exp_mem_positiveDefiniteSymmetricMatrices
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → Matrix n n ℝ}
    (hZ_symm : ∀ᵐ ω ∂μ, (Z ω).IsHermitian)
    (hZ_exp_int : Integrable (fun ω => exp (Z ω)) μ) :
    (∫ ω, exp (Z ω) ∂μ) ∈ Matrix.positiveDefiniteSymmetricMatrices n := by sorry
