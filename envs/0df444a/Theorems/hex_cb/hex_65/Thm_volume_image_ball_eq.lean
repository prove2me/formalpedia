-- Prove2me | Theorems.hex_cb.hex_65.Thm_volume_image_ball_eq
-- name    : volume_image_ball_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:24:58.427967+00:00
-- url     : https://prove2.me/theorems/cb65b560-fe3c-5f54-a740-5d5578a5bd5f
-- title:
--   volume image ball eq: volume image ball eq
-- statement:
--   **Area formula**: `|G(b𝔻)| = ∫_{b𝔻} |G'|²`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L31-L45
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L31-L45

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)

theorem volume_image_ball_eq (hG : DifferentiableOn ℂ G (ball 0 1)) (hinj : InjOn G (ball 0 1))
    {b : ℝ} (hb : b ≤ 1) :
    volume (G '' ball 0 b) = ∫⁻ z in ball 0 b, ENNReal.ofReal (‖deriv G z‖ ^ 2) := by sorry
