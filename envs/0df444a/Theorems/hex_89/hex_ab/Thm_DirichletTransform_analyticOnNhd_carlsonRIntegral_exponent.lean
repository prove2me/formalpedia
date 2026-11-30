-- Prove2me | Theorems.hex_89.hex_ab.Thm_DirichletTransform_analyticOnNhd_carlsonRIntegral_exponent
-- name    : DirichletTransform.analyticOnNhd_carlsonRIntegral_exponent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:23:35.231143+00:00
-- url     : https://prove2.me/theorems/89ab810f-fde3-5811-9fd4-332bd7e6c924
-- title:
--   Dirichlet Transform: analytic On Nhd carlson RIntegral exponent
-- statement:
--   The normalized native R-integral is entire in its exponent.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Exponent.lean#L92-L95
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Exponent.lean#L92-L95

module
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
public import Definitions.hex_f0.hex_b8.Def_Carlson_R_Exponent
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.analyticOnNhd_carlsonRIntegral_exponent {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain) :
    AnalyticOnNhd ℂ (fun t ↦ carlsonRIntegral t b z) Set.univ := by sorry
