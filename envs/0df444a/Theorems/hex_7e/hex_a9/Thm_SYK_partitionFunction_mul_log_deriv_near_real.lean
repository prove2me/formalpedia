-- Prove2me | Theorems.hex_7e.hex_a9.Thm_SYK_partitionFunction_mul_log_deriv_near_real
-- name    : SYK.partitionFunction_mul_log_deriv_near_real
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:01:17.621135+00:00
-- url     : https://prove2.me/theorems/7ea97d96-7c74-59c9-97f7-9ed232974872
-- title:
--   SYK: partition Function mul log deriv near real
-- statement:
--   The existing pointwise logarithmic-derivative formula holds throughout
--   the zero-free disk around a fixed real inverse temperature.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/FiniteDimensionalGibbs.lean#L287-L293
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/FiniteDimensionalGibbs.lean#L287-L293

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

theorem SYK.partitionFunction_mul_log_deriv_near_real [Nonempty d] (β : ℝ)
    {H : Matrix d d ℂ} (hH : star H = H) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℂ, dist z (β : ℂ) < ε →
      partitionFunction z H * logDeriv (fun w : ℂ ↦ partitionFunction w H) z =
        -Matrix.trace (H * gibbsOperator z H) := by sorry
