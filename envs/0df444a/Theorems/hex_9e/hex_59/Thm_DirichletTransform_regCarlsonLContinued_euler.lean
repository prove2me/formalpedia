-- Prove2me | Theorems.hex_9e.hex_59.Thm_DirichletTransform_regCarlsonLContinued_euler
-- name    : DirichletTransform.regCarlsonLContinued_euler
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:00:21.10917+00:00
-- url     : https://prove2.me/theorems/9e59323b-bad5-576f-862a-8e98ab7b205e
-- title:
--   Dirichlet Transform: reg Carlson LContinued euler
-- statement:
--   Equation (2.6): the Euler transformation for L has a minus sign from the
--   reflected exponent. It holds for all complex Dirichlet parameters after regularization.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Relations.lean#L81-L96
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Relations.lean#L81-L96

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

theorem DirichletTransform.regCarlsonLContinued_euler (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain) :
    regCarlsonLContinued t z hz b =
      -(∏ i, z i ^ (-b i)) * regCarlsonLContinued (-(∑ i, b i) - t)
        (fun i => (z i)⁻¹) (carlsonRVariableDomain_inv hz) b := by sorry
