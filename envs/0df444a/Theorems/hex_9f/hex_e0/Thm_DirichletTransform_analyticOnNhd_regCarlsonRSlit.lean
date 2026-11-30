-- Prove2me | Theorems.hex_9f.hex_e0.Thm_DirichletTransform_analyticOnNhd_regCarlsonRSlit
-- name    : DirichletTransform.analyticOnNhd_regCarlsonRSlit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:44:16.838101+00:00
-- url     : https://prove2.me/theorems/9fe08559-8569-5741-a9c5-4746dd44586f
-- title:
--   Dirichlet Transform: analytic On Nhd reg Carlson RSlit
-- statement:
--   The Dirichlet Transform construction uses the analytic On Nhd reg Carlson RSlit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitContinuation.lean#L136-L138
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitContinuation.lean#L136-L138

module
public import Definitions.hex_d6.hex_e9.Def_Carlson_R_SingleIntegral_Continuation
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Definitions.hex_cc.hex_44.Def_Carlson_R_SlitContinuation
set_option autoImplicit true
@[expose] public section
open Complex Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.analyticOnNhd_regCarlsonRSlit (t : ℂ) (b : ι → ℂ) :
    AnalyticOnNhd ℂ (regCarlsonRSlit t b) carlsonRSlitDomain := by sorry
