-- Prove2me | Theorems.hex_c9.hex_5a.Thm_DirichletTransform_regCarlsonRIntegral_tangent
-- name    : DirichletTransform.regCarlsonRIntegral_tangent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:21:30.939186+00:00
-- url     : https://prove2.me/theorems/c95ad37a-9b8e-4e59-8b1a-3db6ac865a28
-- title:
--   Dirichlet Transform: reg Carlson RIntegral tangent
-- statement:
--   The tangential contiguous relation for the power kernel, including equal indices.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Relations.lean#L105-L135
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Relations.lean#L105-L135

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

theorem DirichletTransform.regCarlsonRIntegral_tangent (t : ℂ) {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain) (i j : ι) :
    (z i - z j) * (t *
      regCarlsonRIntegral (t - 1) (addDirichletUnit (addDirichletUnit b i) j) z) =
      regCarlsonRIntegral t (addDirichletUnit b i) z -
        regCarlsonRIntegral t (addDirichletUnit b j) z := by sorry
