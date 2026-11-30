-- Prove2me | Theorems.hex_5f.hex_ba.Thm_DirichletTransform_analyticOnNhd_regCarlsonSSeries_variables
-- name    : DirichletTransform.analyticOnNhd_regCarlsonSSeries_variables
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:43:25.291242+00:00
-- url     : https://prove2.me/theorems/5fba8536-2b9f-5f52-bbac-30378f782104
-- title:
--   Dirichlet Transform: analytic On Nhd reg Carlson SSeries variables
-- statement:
--   The continued S-function is entire in its node vector.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Analytic.lean#L107-L118
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Analytic.lean#L107-L118

module
public import Definitions.hex_d5.hex_e4.Def_Carlson_S_Series
public import Definitions.hex_18.hex_1e.Def_Carlson_S_Analytic
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.analyticOnNhd_regCarlsonSSeries_variables (b : ι → ℂ) :
    AnalyticOnNhd ℂ (fun z : ι → ℂ => regCarlsonSSeries z b) Set.univ := by sorry
