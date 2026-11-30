-- Prove2me | Theorems.hex_64.hex_04.Thm_DirichletTransform_regCarlsonLSlit_eq_integral
-- name    : DirichletTransform.regCarlsonLSlit_eq_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:15:06.816135+00:00
-- url     : https://prove2.me/theorems/64042474-89f4-5ac6-ab31-4388f9c6a2db
-- title:
--   Dirichlet Transform: reg Carlson LSlit eq integral
-- statement:
--   The Dirichlet Transform construction uses the reg Carlson LSlit eq integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitContinuation.lean#L111-L114
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitContinuation.lean#L111-L114

module
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonLSlit_eq_integral (t : ℂ) {b z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) (hb : b ∈ mvBetaConvergent) :
    regCarlsonLSlit t b z = regCarlsonLIntegral t b z := by sorry
