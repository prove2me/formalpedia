-- Prove2me | Theorems.hex_bf.hex_f8.Thm_DirichletTransform_carlsonPartialDeriv_carlsonPartialDeriv_comp_carlsonAffineForm
-- name    : DirichletTransform.carlsonPartialDeriv_carlsonPartialDeriv_comp_carlsonAffineForm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:41:11.606737+00:00
-- url     : https://prove2.me/theorems/bff84bb8-cce6-5980-9f2b-4078bc7bf6c5
-- title:
--   Dirichlet Transform: carlson Partial Deriv carlson Partial Deriv comp carlson Affine Form
-- statement:
--   Mixed partial differentiation of a Carlson kernel introduces the product of the two
--   corresponding simplex coordinates.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/DifferentialOperators.lean#L109-L124
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/DifferentialOperators.lean#L109-L124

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

theorem DirichletTransform.carlsonPartialDeriv_carlsonPartialDeriv_comp_carlsonAffineForm
    {f f' : ℂ → ℂ} {f'' : ℂ} {z : ι → ℂ} {u : ι → ℝ} (i j : ι)
    (hf : ∀ w, HasDerivAt f (f' w) w)
    (hf' : HasDerivAt f' f'' (carlsonAffineForm z u)) :
    carlsonPartialDeriv i
        (carlsonPartialDeriv j (fun z ↦ f (carlsonAffineForm z u))) z =
      (u i : ℂ) * (u j : ℂ) * f'' := by sorry
