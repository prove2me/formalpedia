-- Prove2me | Theorems.hex_d6.hex_27.Thm_DirichletTransform_sum_mul_carlsonPartialDeriv_regCarlsonRIntegral
-- name    : DirichletTransform.sum_mul_carlsonPartialDeriv_regCarlsonRIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:10:57.551925+00:00
-- url     : https://prove2.me/theorems/d6277eb4-1b91-5cad-b036-9e951189543b
-- title:
--   Dirichlet Transform: sum mul carlson Partial Deriv reg Carlson RIntegral
-- statement:
--   Carlson's Euler differential identity, the second equation of Theorem 5.9-2, for the
--   native regularized `R` integral.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Relations.lean#L210-L229
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Relations.lean#L210-L229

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

theorem DirichletTransform.sum_mul_carlsonPartialDeriv_regCarlsonRIntegral
    (t : ℂ) {b z : ι → ℂ} (hb : b ∈ mvBetaConvergent)
    (hz : z ∈ carlsonRVariableDomain) :
    ∑ i, z i * carlsonPartialDeriv i (regCarlsonRIntegral t b) z =
      t * regCarlsonRIntegral t b z := by sorry
