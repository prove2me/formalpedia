-- Prove2me | Theorems.hex_49.hex_7b.Thm_DirichletTransform_analyticOnNhd_cpow_carlsonR_center
-- name    : DirichletTransform.analyticOnNhd_cpow_carlsonR_center
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:36:42.40115+00:00
-- url     : https://prove2.me/theorems/497b2a13-2a21-5fe7-89cc-e3d4dc88af1f
-- title:
--   Dirichlet Transform: analytic On Nhd cpow carlson R center
-- statement:
--   The principal power is holomorphic on any disk centered at a positive real
--   number with that number as radius.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/ZeroParameter.lean#L47-L58
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/ZeroParameter.lean#L47-L58

module
public import Definitions.hex_78.hex_5c.Def_Carlson_ZeroParameter
public import Definitions.hex_26.hex_76.Def_Carlson_R_ZeroParameter
set_option autoImplicit true
@[expose] public section
open Complex Set
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.analyticOnNhd_cpow_carlsonR_center (t : ℂ) (A : ℝ) :
    AnalyticOnNhd ℂ (fun w : ℂ => w ^ t) (Metric.ball (A : ℂ) A) := by sorry
