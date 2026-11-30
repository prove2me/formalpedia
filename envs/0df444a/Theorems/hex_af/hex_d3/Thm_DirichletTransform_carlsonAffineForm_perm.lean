-- Prove2me | Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
-- name    : DirichletTransform.carlsonAffineForm_perm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:34:44.827047+00:00
-- url     : https://prove2.me/theorems/afd387e3-b2d0-4f45-bea6-aedb52f1beb5
-- title:
--   Dirichlet Transform: carlson Affine Form perm
-- statement:
--   Simultaneously permuting the simplex coordinates and the parameters of the affine form
--   does not change that affine form.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Basic.lean#L70-L74
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Basic.lean#L70-L74

module
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Definitions.hex_f5.hex_a4.Def_Dirichlet_Average_Kernel
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Complex.Convex
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonAffineForm_perm (z : ι → ℂ) (σ : Equiv.Perm ι) (u : ι → ℝ) :
    carlsonAffineForm (z ∘ σ) (u ∘ σ) = carlsonAffineForm z u := by sorry
