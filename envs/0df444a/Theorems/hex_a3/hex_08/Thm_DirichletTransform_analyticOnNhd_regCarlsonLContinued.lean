-- Prove2me | Theorems.hex_a3.hex_08.Thm_DirichletTransform_analyticOnNhd_regCarlsonLContinued
-- name    : DirichletTransform.analyticOnNhd_regCarlsonLContinued
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:11:09.737894+00:00
-- url     : https://prove2.me/theorems/a3087476-485f-54ee-a911-2d380130b4ae
-- title:
--   Dirichlet Transform: analytic On Nhd reg Carlson LContinued
-- statement:
--   The Dirichlet Transform construction uses the analytic On Nhd reg Carlson LContinued property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Continuation.lean#L78-L81
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Continuation.lean#L78-L81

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

theorem DirichletTransform.analyticOnNhd_regCarlsonLContinued (t : ℂ) {z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) :
    AnalyticOnNhd ℂ (regCarlsonLContinued t z hz) Set.univ := by sorry
