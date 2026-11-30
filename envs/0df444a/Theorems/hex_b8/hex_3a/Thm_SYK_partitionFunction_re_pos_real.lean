-- Prove2me | Theorems.hex_b8.hex_3a.Thm_SYK_partitionFunction_re_pos_real
-- name    : SYK.partitionFunction_re_pos_real
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:59:04.53814+00:00
-- url     : https://prove2.me/theorems/b83a4cba-59c8-5bb4-a751-3b5f13ee4e77
-- title:
--   SYK: partition Function re pos real
-- statement:
--   Positivity extends from physical nonnegative inverse temperature to
--   every real inverse temperature by reversing the sign of the Hermitian matrix.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/FiniteDimensionalGibbs.lean#L240-L257
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/FiniteDimensionalGibbs.lean#L240-L257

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

theorem SYK.partitionFunction_re_pos_real [Nonempty d] (β : ℝ)
    {H : Matrix d d ℂ} (hH : star H = H) :
    0 < (partitionFunction (β : ℂ) H).re := by sorry
