-- Prove2me | Theorems.hex_c1.hex_4c.Thm_DirichletTransform_stdSimplexCoordMap_scale_eq_line
-- name    : DirichletTransform.stdSimplexCoordMap_scale_eq_line
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:05:48.648757+00:00
-- url     : https://prove2.me/theorems/c14cdc34-3077-5823-9e45-1163fc099034
-- title:
--   Dirichlet Transform: std Simplex Coord Map scale eq line
-- statement:
--   On the standard simplex of the complementary coordinates, the scaled chart is the line
--   from the face point to the vertex `Pi.single i 1`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Smooth.lean#L152-L165
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Smooth.lean#L152-L165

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

theorem DirichletTransform.stdSimplexCoordMap_scale_eq_line (i : ι) (t : ℝ)
    {v : {j : ι // j ≠ i} → ℝ} (hv : ∑ j, v j = 1) :
    stdSimplexCoordMap i (fun j => (1 - t) * v j) =
      (t : ℝ) • Pi.single i (1 : ℝ) + (1 - t) • stdSimplexCoordMap i v := by sorry
