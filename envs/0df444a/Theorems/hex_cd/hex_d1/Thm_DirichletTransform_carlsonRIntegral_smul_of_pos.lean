-- Prove2me | Theorems.hex_cd.hex_d1.Thm_DirichletTransform_carlsonRIntegral_smul_of_pos
-- name    : DirichletTransform.carlsonRIntegral_smul_of_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:29:20.34195+00:00
-- url     : https://prove2.me/theorems/cdd118f2-5e61-5964-a108-8c233b9d0158
-- title:
--   Dirichlet Transform: carlson RIntegral smul of pos
-- statement:
--   The corresponding unregularized homogeneity formula.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Relations.lean#L352-L358
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Relations.lean#L352-L358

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

theorem DirichletTransform.carlsonRIntegral_smul_of_pos (t : ℂ) {b z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) {a : ℝ} (ha : 0 < a) :
    carlsonRIntegral t b (fun i ↦ (a : ℂ) * z i) =
      (a : ℂ) ^ t * carlsonRIntegral t b z := by sorry
