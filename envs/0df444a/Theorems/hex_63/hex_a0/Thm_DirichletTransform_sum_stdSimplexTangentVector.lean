-- Prove2me | Theorems.hex_63.hex_a0.Thm_DirichletTransform_sum_stdSimplexTangentVector
-- name    : DirichletTransform.sum_stdSimplexTangentVector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:20:26.392407+00:00
-- url     : https://prove2.me/theorems/63a0e994-2fbc-43e8-bf78-b20c46fcf105
-- title:
--   Dirichlet Transform: sum std Simplex Tangent Vector
-- statement:
--   A simplex tangent vector has coordinate sum zero.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Smooth.lean#L59-L61
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Smooth.lean#L59-L61

module
public import Definitions.hex_72.hex_19.Def_StdSimplexMeasure_CoordinateRealization
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Definitions.hex_c8.hex_6e.Def_StdSimplexMeasure_Smooth
set_option autoImplicit true
@[expose] public section
open Complex Set Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.sum_stdSimplexTangentVector (j k : ι) :
    ∑ i, stdSimplexTangentVector j k i = 0 := by sorry
