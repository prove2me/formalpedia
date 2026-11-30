-- Prove2me | Theorems.hex_61.hex_87.Thm_DirichletTransform_carlsonLContinued_eq_integral
-- name    : DirichletTransform.carlsonLContinued_eq_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:50:42.325878+00:00
-- url     : https://prove2.me/theorems/6187fd8c-bd6d-5f9a-bd11-d994fb0f0b27
-- title:
--   Dirichlet Transform: carlson LContinued eq integral
-- statement:
--   The Dirichlet Transform construction uses the carlson LContinued eq integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Continuation.lean#L104-L107
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Continuation.lean#L104-L107

module
public import Definitions.hex_96.hex_92.Def_Carlson_L_Basic
public import Definitions.hex_67.hex_14.Def_Carlson_R_JointParameter
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonLContinued_eq_integral (t : ℂ) {b z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) (hb : b ∈ mvBetaConvergent) :
    carlsonLContinued t z hz b = carlsonLIntegral t b z := by sorry
