-- Prove2me | Theorems.hex_ca.hex_10.Thm_dirichletEigenvalue_image_ball_strictAntiOn
-- name    : dirichletEigenvalue_image_ball_strictAntiOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:39:44.83338+00:00
-- url     : https://prove2.me/theorems/ca10e275-4dc6-5100-b624-1f95029f938a
-- title:
--   dirichlet Eigenvalue image ball strict Anti On: dirichlet Eigenvalue image ball strict Anti On
-- statement:
--   For each `j ≥ 1`, `r ↦ λ_j(F(r𝔻))` is
--   strictly decreasing on `(0, 1]`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L8266-L8324
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L8266-L8324

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Complex

theorem dirichletEigenvalue_image_ball_strictAntiOn (F : ℂ → ℂ) (U : Set ℂ)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U) (hinj : InjOn F U)
    {j : ℕ} (hj : 1 ≤ j) :
    StrictAntiOn (fun r : ℝ => dirichletEigenvalue (F '' ball 0 r) j) (Ioc 0 1) := by sorry
