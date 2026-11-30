-- Prove2me | Theorems.hex_ce.hex_52.Thm_DirichletTransform_analyticOnNhd_carlsonRSlit
-- name    : DirichletTransform.analyticOnNhd_carlsonRSlit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:36:04.373308+00:00
-- url     : https://prove2.me/theorems/ce52e4ad-a724-5e12-b207-b1a08145020a
-- title:
--   Dirichlet Transform: analytic On Nhd carlson RSlit
-- statement:
--   The Dirichlet Transform construction uses the analytic On Nhd carlson RSlit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitContinuation.lean#L150-L152
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitContinuation.lean#L150-L152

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

theorem DirichletTransform.analyticOnNhd_carlsonRSlit (t : ℂ) (b : ι → ℂ) :
    AnalyticOnNhd ℂ (carlsonRSlit t b) carlsonRSlitDomain := by sorry
