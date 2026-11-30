-- Prove2me | Theorems.hex_55.hex_f7.Thm_SYK_partitionFunction_re_pos_near_real
-- name    : SYK.partitionFunction_re_pos_near_real
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:57:49.110861+00:00
-- url     : https://prove2.me/theorems/55f7f4b2-e749-51bf-80da-d278ba077c1e
-- title:
--   SYK: partition Function re pos near real
-- statement:
--   For a fixed Hermitian matrix and real inverse temperature,
--   the partition function has positive real part on some complex disk. The
--   radius may depend on both the matrix and the center.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/FiniteDimensionalGibbs.lean#L262-L272
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/FiniteDimensionalGibbs.lean#L262-L272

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

theorem SYK.partitionFunction_re_pos_near_real [Nonempty d] (β : ℝ)
    {H : Matrix d d ℂ} (hH : star H = H) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℂ, dist z (β : ℂ) < ε →
      0 < (partitionFunction z H).re := by sorry
