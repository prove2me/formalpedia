-- Prove2me | Theorems.hex_d5.hex_61.Thm_DirichletTransform_stdSimplexCoordMap_add_single
-- name    : DirichletTransform.stdSimplexCoordMap_add_single
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:18.748931+00:00
-- url     : https://prove2.me/theorems/d5610bf6-9fe0-5aae-baea-7a84a48357ec
-- title:
--   Dirichlet Transform: std Simplex Coord Map add single
-- statement:
--   The Dirichlet Transform construction uses the std Simplex Coord Map add single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Smooth.lean#L283-L299
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Smooth.lean#L283-L299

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

theorem DirichletTransform.stdSimplexCoordMap_add_single (i : ι) (j : {j : ι // j ≠ i})
    (x : {j : ι // j ≠ i} → ℝ) (t : ℝ) :
    stdSimplexCoordMap i (x + t • Pi.single j 1) =
      stdSimplexCoordMap i x + t • (Pi.single (j : ι) 1 - Pi.single i 1) := by sorry
