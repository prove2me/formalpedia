-- Prove2me | Theorems.hex_93.hex_dc.Thm_contDiffOn_holU
-- name    : contDiffOn_holU
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:27:25.620197+00:00
-- url     : https://prove2.me/theorems/93dcb25a-0f64-53bd-b35c-d087f1023204
-- title:
--   cont Diff On hol U: cont Diff On hol U
-- statement:
--   `r ↦ U_r` is continuously differentiable in operator
--   norm on `[0, b]` for `0 < b < 1`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L854-L875
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L854-L875

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology Asymptotics
variable {G : ℂ → ℂ} (k : ℝ)

theorem contDiffOn_holU (hG : DifferentiableOn ℂ G (ball 0 1)) {b : ℝ} (hb0 : 0 < b)
    (hb1 : b < 1) : ContDiffOn ℝ 1 (holU G k) (Icc 0 b) := by sorry
