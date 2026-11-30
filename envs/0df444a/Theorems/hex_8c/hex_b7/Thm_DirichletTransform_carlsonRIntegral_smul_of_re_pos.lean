-- Prove2me | Theorems.hex_8c.hex_b7.Thm_DirichletTransform_carlsonRIntegral_smul_of_re_pos
-- name    : DirichletTransform.carlsonRIntegral_smul_of_re_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:56:51.678078+00:00
-- url     : https://prove2.me/theorems/8cb700fa-c5df-4e6f-b35f-d9b1a10f57cc
-- title:
--   Dirichlet Transform: carlson RIntegral smul of re pos
-- statement:
--   Unregularized complex homogeneity with the same principal-branch hypotheses.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Relations.lean#L393-L398
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Relations.lean#L393-L398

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

theorem DirichletTransform.carlsonRIntegral_smul_of_re_pos (t : ℂ) {a : ℂ} (ha : 0 < a.re)
    {b z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain) :
    carlsonRIntegral t b (fun i => a * z i) = a ^ t * carlsonRIntegral t b z := by sorry
