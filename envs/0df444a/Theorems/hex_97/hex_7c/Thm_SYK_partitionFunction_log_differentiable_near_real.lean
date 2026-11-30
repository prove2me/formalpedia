-- Prove2me | Theorems.hex_97.hex_7c.Thm_SYK_partitionFunction_log_differentiable_near_real
-- name    : SYK.partitionFunction_log_differentiable_near_real
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:01:18.482232+00:00
-- url     : https://prove2.me/theorems/977c9eb9-e7fd-58d6-a83a-54d5de6954fe
-- title:
--   SYK: partition Function log differentiable near real
-- statement:
--   On a possibly smaller local disk, the principal complex logarithm of the
--   partition function is holomorphic: its values stay in the right half-plane,
--   away from the branch cut.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/FiniteDimensionalGibbs.lean#L298-L309
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/FiniteDimensionalGibbs.lean#L298-L309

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

theorem SYK.partitionFunction_log_differentiable_near_real [Nonempty d] (β : ℝ)
    {H : Matrix d d ℂ} (hH : star H = H) :
    ∃ ε : ℝ, 0 < ε ∧ DifferentiableOn ℂ
      (fun z : ℂ ↦ Complex.log (partitionFunction z H))
      (Metric.ball (β : ℂ) ε) := by sorry
