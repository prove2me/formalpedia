-- Prove2me | Theorems.hex_9d.hex_44.Thm_DirichletTransform_ContDiffNearStdSimplex_tangentDeriv
-- name    : DirichletTransform.ContDiffNearStdSimplex.tangentDeriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:10.023908+00:00
-- url     : https://prove2.me/theorems/9d44a6d3-5992-5a3a-b751-92c0d5b37ad2
-- title:
--   Cont Diff Near Std Simplex: tangent Deriv
-- statement:
--   Taking one tangential derivative consumes one order of differentiability near the
--   simplex. This is the differential operator used in the boundary integration-by-parts
--   recursion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Smooth.lean#L84-L91
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Smooth.lean#L84-L91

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

theorem DirichletTransform.ContDiffNearStdSimplex.tangentDeriv {N : ℕ} {f : (ι → ℝ) → ℂ}
    (hf : ContDiffNearStdSimplex (N + 1) f) (j k : ι) :
    ContDiffNearStdSimplex N (stdSimplexTangentDeriv j k f) := by sorry
