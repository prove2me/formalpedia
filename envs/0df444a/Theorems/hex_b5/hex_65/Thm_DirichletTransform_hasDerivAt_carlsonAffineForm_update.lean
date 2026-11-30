-- Prove2me | Theorems.hex_b5.hex_65.Thm_DirichletTransform_hasDerivAt_carlsonAffineForm_update
-- name    : DirichletTransform.hasDerivAt_carlsonAffineForm_update
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:39:31.176926+00:00
-- url     : https://prove2.me/theorems/b5656523-2c96-5723-b1ce-445db1e49126
-- title:
--   Dirichlet Transform: has Deriv At carlson Affine Form update
-- statement:
--   As a function of one variable `z i`, Carlson's affine form has derivative `u i`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/DifferentialOperators.lean#L63-L69
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/DifferentialOperators.lean#L63-L69

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Definitions.hex_f0.hex_e2.Def_Dirichlet_Average_DifferentialOperators
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open DirichletTransform
open Complex
open scoped Classical
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.hasDerivAt_carlsonAffineForm_update (z : ι → ℂ) (u : ι → ℝ) (i : ι) :
    HasDerivAt (fun w ↦ carlsonAffineForm (Function.update z i w) u) (u i : ℂ) (z i) := by sorry
