-- Prove2me | Theorems.hex_ba.hex_a8.Thm_DirichletTransform_regCarlsonRIntegral_add_one_eq_sum_mul_update
-- name    : DirichletTransform.regCarlsonRIntegral_add_one_eq_sum_mul_update
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:22:37.421105+00:00
-- url     : https://prove2.me/theorems/baa8e0f5-c9ba-568b-aa4c-5f08651cd69d
-- title:
--   Dirichlet Transform: reg Carlson RIntegral add one eq sum mul update
-- statement:
--   Carlson's second associated-function relation 5.9-5, in regularized form.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Relations.lean#L42-L102
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Relations.lean#L42-L102

module
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
public import Definitions.hex_30.hex_c7.Def_Dirichlet_Average_Associated
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonRIntegral_add_one_eq_sum_mul_update (t : ℂ) {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain) :
    regCarlsonRIntegral (t + 1) b z =
      ∑ i, b i * z i * regCarlsonRIntegral t (Function.update b i (b i + 1)) z := by sorry
