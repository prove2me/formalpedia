-- Prove2me | Theorems.hex_cf.hex_02.Thm_DirichletTransform_ContDiffNearStdSimplex_of_le
-- name    : DirichletTransform.ContDiffNearStdSimplex.of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:05:41.034589+00:00
-- url     : https://prove2.me/theorems/cf02771f-3d48-4839-886c-f5933ff04266
-- title:
--   Cont Diff Near Std Simplex: of le
-- statement:
--   Having more derivatives near the simplex implies having any smaller number of derivatives
--   there.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Smooth.lean#L39-L43
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Smooth.lean#L39-L43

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

theorem DirichletTransform.ContDiffNearStdSimplex.of_le {N M : ℕ} (hNM : N ≤ M)
    {f : (ι → ℝ) → ℂ} (hf : ContDiffNearStdSimplex M f) :
    ContDiffNearStdSimplex N f := by sorry
