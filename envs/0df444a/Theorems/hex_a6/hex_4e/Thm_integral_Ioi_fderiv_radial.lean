-- Prove2me | Theorems.hex_a6.hex_4e.Thm_integral_Ioi_fderiv_radial
-- name    : integral_Ioi_fderiv_radial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:40:44.555485+00:00
-- url     : https://prove2.me/theorems/a64e6df5-097b-569e-9da5-68ec71f3d1c5
-- title:
--   integral Ioi fderiv radial: integral Ioi fderiv radial
-- statement:
--   The radial integral `∫₀^∞ Dh(w - r e)(e) dr = h(w)`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5475-L5522
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5475-L5522

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology

theorem integral_Ioi_fderiv_radial {h : ℂ → ℝ} (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h)
    (w e : ℂ) (he : ‖e‖ = 1) :
    ∫ r in Ioi (0 : ℝ), fderiv ℝ h (w - r * e) e = h w := by sorry
