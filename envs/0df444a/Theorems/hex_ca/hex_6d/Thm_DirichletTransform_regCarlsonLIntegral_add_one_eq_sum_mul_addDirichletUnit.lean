-- Prove2me | Theorems.hex_ca.hex_6d.Thm_DirichletTransform_regCarlsonLIntegral_add_one_eq_sum_mul_addDirichletUnit
-- name    : DirichletTransform.regCarlsonLIntegral_add_one_eq_sum_mul_addDirichletUnit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:57:23.950134+00:00
-- url     : https://prove2.me/theorems/ca6dadb9-49b5-5ad0-a1c7-02d492a5eec6
-- title:
--   Dirichlet Transform: reg Carlson LIntegral add one eq sum mul add Dirichlet Unit
-- statement:
--   The exponent-raising relation on the native convergence region.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Associated.lean#L70-L76
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Associated.lean#L70-L76

module
public import Definitions.hex_f0.hex_fe.Def_Carlson_L_Relations
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_2d.hex_05.Def_Dirichlet_Average_ContinuedRelations
public import Definitions.hex_98.hex_ce.Def_Carlson_L_Associated
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonLIntegral_add_one_eq_sum_mul_addDirichletUnit (t : ℂ) {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain) :
    regCarlsonLIntegral (t + 1) b z =
      ∑ i, b i * z i * regCarlsonLIntegral t (addDirichletUnit b i) z := by sorry
