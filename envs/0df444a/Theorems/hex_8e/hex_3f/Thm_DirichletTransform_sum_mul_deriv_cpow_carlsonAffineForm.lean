-- Prove2me | Theorems.hex_8e.hex_3f.Thm_DirichletTransform_sum_mul_deriv_cpow_carlsonAffineForm
-- name    : DirichletTransform.sum_mul_deriv_cpow_carlsonAffineForm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:11:19.31229+00:00
-- url     : https://prove2.me/theorems/8e3f1519-17e4-4c95-bc48-1f502133ce19
-- title:
--   Dirichlet Transform: sum mul deriv cpow carlson Affine Form
-- statement:
--   Euler's differential identity for the pointwise power kernel, corresponding to
--   the second equation of Theorem 5.9-2.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Deriv.lean#L159-L181
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Deriv.lean#L159-L181

module
public import Definitions.hex_48.hex_ae.Def_Carlson_R_Continuation
public import Definitions.hex_30.hex_c7.Def_Dirichlet_Average_Associated
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.sum_mul_deriv_cpow_carlsonAffineForm (t : ℂ) {z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) {u : ι → ℝ}
    (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι) :
    ∑ i, z i * deriv (fun w ↦ carlsonAffineForm (Function.update z i w) u ^ t) (z i) =
      t * carlsonAffineForm z u ^ t := by sorry
