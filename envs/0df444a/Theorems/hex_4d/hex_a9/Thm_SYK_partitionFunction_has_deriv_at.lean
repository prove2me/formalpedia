-- Prove2me | Theorems.hex_4d.hex_a9.Thm_SYK_partitionFunction_has_deriv_at
-- name    : SYK.partitionFunction_has_deriv_at
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:57:48.454145+00:00
-- url     : https://prove2.me/theorems/4da9141f-8f58-5375-bc77-e36f193ff6f3
-- title:
--   SYK: partition Function has deriv at
-- statement:
--   The complex derivative of the finite-dimensional partition function.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/FiniteDimensionalGibbs.lean#L146-L155
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/FiniteDimensionalGibbs.lean#L146-L155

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

theorem SYK.partitionFunction_has_deriv_at (H : Matrix d d ℂ) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ partitionFunction w H)
      (-Matrix.trace (H * gibbsOperator z H)) z := by sorry
