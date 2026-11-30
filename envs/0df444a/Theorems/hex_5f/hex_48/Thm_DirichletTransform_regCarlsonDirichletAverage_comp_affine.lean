-- Prove2me | Theorems.hex_5f.hex_48.Thm_DirichletTransform_regCarlsonDirichletAverage_comp_affine
-- name    : DirichletTransform.regCarlsonDirichletAverage_comp_affine
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:56:33.40259+00:00
-- url     : https://prove2.me/theorems/5f482611-8ccf-4b7b-bec1-353ef6e88972
-- title:
--   Dirichlet Transform: reg Carlson Dirichlet Average comp affine
-- statement:
--   Precomposing the averaged function by an affine map is equivalent to applying the same
--   affine map to every variable.  This is Carlson's Theorem 5.2-6.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Basic.lean#L134-L142
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Basic.lean#L134-L142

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

theorem DirichletTransform.regCarlsonDirichletAverage_comp_affine (b z : ι → ℂ) (f : ℂ → ℂ) (a t : ℂ) :
    regCarlsonDirichletAverage b z (fun w ↦ f (a * w + t)) =
      regCarlsonDirichletAverage b (fun i ↦ a * z i + t) f := by sorry
