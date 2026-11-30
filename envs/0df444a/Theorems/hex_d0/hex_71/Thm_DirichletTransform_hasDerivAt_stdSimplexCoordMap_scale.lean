-- Prove2me | Theorems.hex_d0.hex_71.Thm_DirichletTransform_hasDerivAt_stdSimplexCoordMap_scale
-- name    : DirichletTransform.hasDerivAt_stdSimplexCoordMap_scale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:13:30.168075+00:00
-- url     : https://prove2.me/theorems/d07111da-6a5f-4ca3-b586-790520246e20
-- title:
--   Dirichlet Transform: has Deriv At std Simplex Coord Map scale
-- statement:
--   The Dirichlet Transform construction uses the has Deriv At std Simplex Coord Map scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Smooth.lean#L167-L184
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Smooth.lean#L167-L184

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

theorem DirichletTransform.hasDerivAt_stdSimplexCoordMap_scale (i : ι) (t : ℝ)
    {v : {j : ι // j ≠ i} → ℝ} (hv : ∑ j, v j = 1) :
    HasDerivAt (fun s : ℝ => stdSimplexCoordMap i (fun j => (1 - s) * v j))
      (Pi.single i (1 : ℝ) - stdSimplexCoordMap i v) t := by sorry
