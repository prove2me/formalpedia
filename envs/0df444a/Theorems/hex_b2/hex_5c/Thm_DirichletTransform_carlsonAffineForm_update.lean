-- Prove2me | Theorems.hex_b2.hex_5c.Thm_DirichletTransform_carlsonAffineForm_update
-- name    : DirichletTransform.carlsonAffineForm_update
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:58:32.161505+00:00
-- url     : https://prove2.me/theorems/b25c5a54-38a7-4246-8b9a-f04ca4964ad1
-- title:
--   Dirichlet Transform: carlson Affine Form update
-- statement:
--   Updating one parameter of Carlson's affine form changes its value by the corresponding
--   simplex coordinate times the change in that parameter.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/DifferentialOperators.lean#L43-L60
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/DifferentialOperators.lean#L43-L60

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

theorem DirichletTransform.carlsonAffineForm_update (z : ι → ℂ) (u : ι → ℝ) (i : ι) (w : ℂ) :
    carlsonAffineForm (Function.update z i w) u =
      carlsonAffineForm z u + (u i : ℂ) * (w - z i) := by sorry
