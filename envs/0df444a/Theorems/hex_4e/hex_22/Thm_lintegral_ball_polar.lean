-- Prove2me | Theorems.hex_4e.hex_22.Thm_lintegral_ball_polar
-- name    : lintegral_ball_polar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:25:08.202719+00:00
-- url     : https://prove2.me/theorems/4e22a96e-557e-5ce1-8fd6-31c101982c3a
-- title:
--   lintegral ball polar: lintegral ball polar
-- statement:
--   Integration over a disk in polar coordinates.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L48-L81
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L48-L81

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

theorem lintegral_ball_polar {b : ℝ} (g : ℂ → ENNReal) (hg : Measurable g) :
    ∫⁻ z in ball 0 b, g z =
      ∫⁻ r in Ioo 0 b, ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal r * g (r * exp (θ * I)) := by sorry
