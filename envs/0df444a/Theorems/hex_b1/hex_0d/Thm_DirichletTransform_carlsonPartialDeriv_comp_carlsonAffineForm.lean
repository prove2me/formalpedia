-- Prove2me | Theorems.hex_b1.hex_0d.Thm_DirichletTransform_carlsonPartialDeriv_comp_carlsonAffineForm
-- name    : DirichletTransform.carlsonPartialDeriv_comp_carlsonAffineForm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:50:31.916692+00:00
-- url     : https://prove2.me/theorems/b10dd0a3-ccfe-52ad-8329-8e0c315da067
-- title:
--   Dirichlet Transform: carlson Partial Deriv comp carlson Affine Form
-- statement:
--   The partial derivative of a Carlson kernel is the derivative of the univariate function
--   times the corresponding simplex coordinate.  This is the pointwise form of Carlson's
--   formula (5.3-2).
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/DifferentialOperators.lean#L100-L105
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/DifferentialOperators.lean#L100-L105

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

theorem DirichletTransform.carlsonPartialDeriv_comp_carlsonAffineForm {f : ℂ → ℂ} {f' : ℂ}
    {z : ι → ℂ} {u : ι → ℝ} (i : ι)
    (hf : HasDerivAt f f' (carlsonAffineForm z u)) :
    carlsonPartialDeriv i (fun z ↦ f (carlsonAffineForm z u)) z = (u i : ℂ) * f' := by sorry
