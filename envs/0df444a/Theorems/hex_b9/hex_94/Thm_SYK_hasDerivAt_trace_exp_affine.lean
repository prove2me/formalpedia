-- Prove2me | Theorems.hex_b9.hex_94.Thm_SYK_hasDerivAt_trace_exp_affine
-- name    : SYK.hasDerivAt_trace_exp_affine
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:01:24.528276+00:00
-- url     : https://prove2.me/theorems/b9949638-0976-59e0-ab2c-c4a634c0409f
-- title:
--   SYK: has Deriv At trace exp affine
-- statement:
--   The SYK construction uses the has Deriv At trace exp affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/FiniteDimensionalGibbs.lean#L416-L544
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/FiniteDimensionalGibbs.lean#L416-L544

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
variable {d : Type*} [Fintype d] [DecidableEq d]

theorem SYK.hasDerivAt_trace_exp_affine [Nonempty d]
    (A B : Matrix d d ℂ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ Matrix.trace (NormedSpace.exp (A + s • B)))
      (Matrix.trace (B * NormedSpace.exp (A + t • B))) t := by sorry
