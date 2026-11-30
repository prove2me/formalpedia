-- Prove2me | Theorems.hex_8d.hex_24.Thm_DirichletTransform_analyticOnNhd_regCarlsonLSlit_exponent_parameters
-- name    : DirichletTransform.analyticOnNhd_regCarlsonLSlit_exponent_parameters
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:25:20.558382+00:00
-- url     : https://prove2.me/theorems/8d2473ef-a8a1-51ee-b99e-aa8050d77c8c
-- title:
--   Dirichlet Transform: analytic On Nhd reg Carlson LSlit exponent parameters
-- statement:
--   The Dirichlet Transform construction uses the analytic On Nhd reg Carlson LSlit exponent parameters property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitContinuation.lean#L80-L88
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitContinuation.lean#L80-L88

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

theorem DirichletTransform.analyticOnNhd_regCarlsonLSlit_exponent_parameters {z : ι → ℂ}
    (hz : z ∈ carlsonRSlitDomain) :
    AnalyticOnNhd ℂ (fun p : Option ι → ℂ =>
      regCarlsonLSlit (p none) (fun i => p (some i)) z) univ := by sorry
