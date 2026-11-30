-- Prove2me | Theorems.hex_cf.hex_f2.Thm_DirichletTransform_hasFDerivAt_carlsonSimplex
-- name    : DirichletTransform.hasFDerivAt_carlsonSimplex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:04:31.500186+00:00
-- url     : https://prove2.me/theorems/cff2830f-55de-5cbc-9339-e238120630d2
-- title:
--   Dirichlet Transform: has FDeriv At carlson Simplex
-- statement:
--   The affine form has its defining real-linear map as its Fréchet derivative.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Kernel.lean#L101-L105
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Kernel.lean#L101-L105

module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Definitions.hex_b5.hex_0e.Def_StdSimplexMeasure_Intrinsic
public import Mathlib.Analysis.Convex.Combination
public import Definitions.hex_f5.hex_a4.Def_Dirichlet_Average_Kernel
set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.hasFDerivAt_carlsonSimplex (z : ι → ℂ) (u : ι → ℝ) :
    HasFDerivAt (carlsonAffineForm z) (carlsonSimplexCLM z) u := by sorry
