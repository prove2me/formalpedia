-- Prove2me | Theorems.hex_60.hex_45.Thm_DirichletTransform_carlsonIteratedPartialDeriv_comp_carlsonAffineForm
-- name    : DirichletTransform.carlsonIteratedPartialDeriv_comp_carlsonAffineForm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:14:04.339628+00:00
-- url     : https://prove2.me/theorems/604540ae-5238-57d4-964a-c8aa13e8623a
-- title:
--   Dirichlet Transform: carlson Iterated Partial Deriv comp carlson Affine Form
-- statement:
--   Iterated partial differentiation of a Carlson kernel introduces the corresponding product
--   of simplex coordinates.  This is the pointwise core of Carlson's formula (5.3-2).
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/DifferentialOperators.lean#L153-L176
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/DifferentialOperators.lean#L153-L176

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

theorem DirichletTransform.carlsonIteratedPartialDeriv_comp_carlsonAffineForm
    {f : ℂ → ℂ}
    (hf : ∀ n w, HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f w) w)
    (is : List ι) (z : ι → ℂ) (u : ι → ℝ) :
    carlsonIteratedPartialDeriv is (fun z => f (carlsonAffineForm z u)) z =
      (is.map fun i => (u i : ℂ)).prod *
        iteratedDeriv is.length f (carlsonAffineForm z u) := by sorry
