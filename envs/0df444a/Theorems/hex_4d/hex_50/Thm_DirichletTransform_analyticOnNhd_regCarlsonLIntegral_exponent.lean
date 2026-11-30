-- Prove2me | Theorems.hex_4d.hex_50.Thm_DirichletTransform_analyticOnNhd_regCarlsonLIntegral_exponent
-- name    : DirichletTransform.analyticOnNhd_regCarlsonLIntegral_exponent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:58:43.918038+00:00
-- url     : https://prove2.me/theorems/4d50139b-a08b-532a-88a3-0dabcd39706f
-- title:
--   Dirichlet Transform: analytic On Nhd reg Carlson LIntegral exponent
-- statement:
--   The native L-integral is entire in its exponent on the convergence region.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Basic.lean#L52-L59
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Basic.lean#L52-L59

module
public import Definitions.hex_f0.hex_b8.Def_Carlson_R_Exponent
public import Definitions.hex_96.hex_92.Def_Carlson_L_Basic
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.analyticOnNhd_regCarlsonLIntegral_exponent {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain) :
    AnalyticOnNhd ℂ (fun t => regCarlsonLIntegral t b z) Set.univ := by sorry
