-- Prove2me | Theorems.hex_72.hex_54.Thm_DirichletTransform_regCarlsonLContinued_eq_sum_addDirichletUnit
-- name    : DirichletTransform.regCarlsonLContinued_eq_sum_addDirichletUnit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:48:53.919181+00:00
-- url     : https://prove2.me/theorems/72548e76-0294-54c8-8689-c04c7b8f24f9
-- title:
--   Dirichlet Transform: reg Carlson LContinued eq sum add Dirichlet Unit
-- statement:
--   Equation (3.1), after Gamma regularization.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Relations.lean#L28-L38
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Relations.lean#L28-L38

module
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
public import Definitions.hex_69.hex_cc.Def_Carlson_R_EulerTransform
public import Definitions.hex_f0.hex_fe.Def_Carlson_L_Relations
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonLContinued_eq_sum_addDirichletUnit (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain) :
    regCarlsonLContinued t z hz b =
      ∑ i, b i * regCarlsonLContinued t z hz (addDirichletUnit b i) := by sorry
