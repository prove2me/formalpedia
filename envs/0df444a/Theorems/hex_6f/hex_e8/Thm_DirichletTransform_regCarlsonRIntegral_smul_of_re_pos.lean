-- Prove2me | Theorems.hex_6f.hex_e8.Thm_DirichletTransform_regCarlsonRIntegral_smul_of_re_pos
-- name    : DirichletTransform.regCarlsonRIntegral_smul_of_re_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:54:40.946184+00:00
-- url     : https://prove2.me/theorems/6fe8d978-d22d-5d78-81c0-cfe5f3698e2b
-- title:
--   Dirichlet Transform: reg Carlson RIntegral smul of re pos
-- statement:
--   Complex homogeneity on the right half-plane, with explicit principal-branch control.
--   The scaled variables need not themselves be in the right half-plane.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Relations.lean#L375-L390
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Relations.lean#L375-L390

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

theorem DirichletTransform.regCarlsonRIntegral_smul_of_re_pos (t : ℂ) {a : ℂ} (ha : 0 < a.re)
    {b z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain) :
    regCarlsonRIntegral t b (fun i => a * z i) =
      a ^ t * regCarlsonRIntegral t b z := by sorry
