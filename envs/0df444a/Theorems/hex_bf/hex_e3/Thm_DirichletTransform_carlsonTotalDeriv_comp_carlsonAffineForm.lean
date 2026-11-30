-- Prove2me | Theorems.hex_bf.hex_e3.Thm_DirichletTransform_carlsonTotalDeriv_comp_carlsonAffineForm
-- name    : DirichletTransform.carlsonTotalDeriv_comp_carlsonAffineForm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:14:10.265739+00:00
-- url     : https://prove2.me/theorems/bfe33218-1f04-5ba1-8c0b-9aac1fa88a89
-- title:
--   Dirichlet Transform: carlson Total Deriv comp carlson Affine Form
-- statement:
--   The total Carlson derivative of a pointwise kernel is the ordinary derivative of the
--   averaged function, because simplex coordinates sum to one.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/DifferentialOperators.lean#L184-L191
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/DifferentialOperators.lean#L184-L191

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

theorem DirichletTransform.carlsonTotalDeriv_comp_carlsonAffineForm
    {f : ℂ → ℂ} {f' : ℂ} {z : ι → ℂ} {u : ι → ℝ}
    (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι) (hf : HasDerivAt f f' (carlsonAffineForm z u)) :
    carlsonTotalDeriv (fun z => f (carlsonAffineForm z u)) z = f' := by sorry
