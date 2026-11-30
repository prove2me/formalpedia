-- Prove2me | Theorems.hex_54.hex_e6.Thm_DirichletTransform_carlsonAffineFormCLM_apply
-- name    : DirichletTransform.carlsonAffineFormCLM_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:48.629488+00:00
-- url     : https://prove2.me/theorems/54e603e7-1a6e-4ba7-b2b8-6dd808576e62
-- title:
--   Dirichlet Transform: carlson Affine Form CLM apply
-- statement:
--   Evaluation of the continuous-linear version of Carlson's affine form.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Kernel.lean#L45-L47
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Kernel.lean#L45-L47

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

theorem DirichletTransform.carlsonAffineFormCLM_apply (u : ι → ℝ) (z : ι → ℂ) :
    carlsonAffineFormCLM u z = carlsonAffineForm z u := by sorry
