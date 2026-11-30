-- Prove2me | Theorems.hex_c3.hex_52.Thm_DirichletTransform_HasDerivAt_comp_carlsonAffineForm_update
-- name    : DirichletTransform.HasDerivAt.comp_carlsonAffineForm_update
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:49:49.822255+00:00
-- url     : https://prove2.me/theorems/c3523204-947d-55a0-9475-e6709f590305
-- title:
--   Has Deriv At: comp carlson Affine Form update
-- statement:
--   Differentiating a composed Carlson kernel with respect to `z i` introduces the factor
--   `u i`.  This is the pointwise identity underlying Carlson's formula (5.3-2).
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/DifferentialOperators.lean#L73-L82
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/DifferentialOperators.lean#L73-L82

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

theorem DirichletTransform.HasDerivAt.comp_carlsonAffineForm_update {f : ℂ → ℂ} {f' : ℂ}
    {z : ι → ℂ} {u : ι → ℝ} (i : ι)
    (hf : HasDerivAt f f' (carlsonAffineForm z u)) :
    HasDerivAt (fun w ↦ f (carlsonAffineForm (Function.update z i w) u))
      ((u i : ℂ) * f') (z i) := by sorry
