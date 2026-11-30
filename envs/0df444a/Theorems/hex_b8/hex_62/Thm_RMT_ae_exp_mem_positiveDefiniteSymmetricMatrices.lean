-- Prove2me | Theorems.hex_b8.hex_62.Thm_RMT_ae_exp_mem_positiveDefiniteSymmetricMatrices
-- name    : RMT.ae_exp_mem_positiveDefiniteSymmetricMatrices
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:26:51.448629+00:00
-- url     : https://prove2.me/theorems/b86258dd-e854-5a56-9c9b-d20d2ea38606
-- title:
--   RMT: ae exp mem positive Definite Symmetric Matrices
-- statement:
--   If `Z` is Hermitian a.e., then `exp Z` lies in the positive-definite domain a.e.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Lieb.lean#L139-L144
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Lieb.lean#L139-L144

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

theorem RMT.ae_exp_mem_positiveDefiniteSymmetricMatrices
    {μ : Measure Ω} {Z : Ω → Matrix n n ℝ}
    (hZ_symm : ∀ᵐ ω ∂μ, (Z ω).IsHermitian) :
    ∀ᵐ ω ∂μ, exp (Z ω) ∈ Matrix.positiveDefiniteSymmetricMatrices n := by sorry
