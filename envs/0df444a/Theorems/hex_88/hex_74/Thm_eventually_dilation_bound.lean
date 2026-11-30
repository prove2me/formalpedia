-- Prove2me | Theorems.hex_88.hex_74.Thm_eventually_dilation_bound
-- name    : eventually_dilation_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:23:23.343434+00:00
-- url     : https://prove2.me/theorems/88747e57-ebc8-5af2-bc2b-56d746392eea
-- title:
--   eventually dilation bound: eventually dilation bound
-- statement:
--   Uniform control of the dilation factor: for `t > 1` and `s > r` close to `r`,
--   `(s/r)² |F'((s/r)ζ)|² ≤ t |F'(ζ)|²` on `ball 0 r`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L7887-L7942
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L7887-L7942

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Complex

theorem eventually_dilation_bound (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U) (hinj : InjOn F U)
    {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 1 < t) :
    ∃ δ > 0, ∀ s, r ≤ s → s < r + δ → s ≤ 1 → ∀ ζ ∈ ball (0 : ℂ) r,
      (s / r) ^ 2 * ‖deriv F (((s / r : ℝ) : ℂ) * ζ)‖ ^ 2 ≤ t * ‖deriv F ζ‖ ^ 2 := by sorry
