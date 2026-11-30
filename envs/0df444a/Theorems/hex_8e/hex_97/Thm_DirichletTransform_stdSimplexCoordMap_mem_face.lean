-- Prove2me | Theorems.hex_8e.hex_97.Thm_DirichletTransform_stdSimplexCoordMap_mem_face
-- name    : DirichletTransform.stdSimplexCoordMap_mem_face
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:05:44.869541+00:00
-- url     : https://prove2.me/theorems/8e9774a1-8aa1-5603-80aa-fb2b3b1ceccb
-- title:
--   Dirichlet Transform: std Simplex Coord Map mem face
-- statement:
--   The coordinate map sends the smaller standard simplex onto the face where coordinate `i`
--   is zero.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Smooth.lean#L103-L107
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Smooth.lean#L103-L107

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

theorem DirichletTransform.stdSimplexCoordMap_mem_face (i : ι)
    {v : {j : ι // j ≠ i} → ℝ} (hv : v ∈ Convexity.StdSimplex.coordinateSet ℝ {j : ι // j ≠ i}) :
    stdSimplexCoordMap i v ∈ Convexity.StdSimplex.coordinateSet ℝ ι := by sorry
