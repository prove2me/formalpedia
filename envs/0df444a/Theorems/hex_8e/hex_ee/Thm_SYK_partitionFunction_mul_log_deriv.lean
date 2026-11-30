-- Prove2me | Theorems.hex_8e.hex_ee.Thm_SYK_partitionFunction_mul_log_deriv
-- name    : SYK.partitionFunction_mul_log_deriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:59:02.660475+00:00
-- url     : https://prove2.me/theorems/8eeed84c-baf4-507a-8ec5-7a23f1fb122e
-- title:
--   SYK: partition Function mul log deriv
-- statement:
--   At a nonzero partition function, its logarithmic derivative has the usual quotient form.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/FiniteDimensionalGibbs.lean#L168-L173
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/FiniteDimensionalGibbs.lean#L168-L173

module
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators ComplexOrder ENNReal NNReal
open scoped MatrixOrder
open scoped Matrix.Norms.Operator
open SYK
variable {d : Type*} [Fintype d] [DecidableEq d]

theorem SYK.partitionFunction_mul_log_deriv (H : Matrix d d ℂ) (z : ℂ)
    (hZ : partitionFunction z H ≠ 0) :
    partitionFunction z H * logDeriv (fun w : ℂ ↦ partitionFunction w H) z =
      -Matrix.trace (H * gibbsOperator z H) := by sorry
