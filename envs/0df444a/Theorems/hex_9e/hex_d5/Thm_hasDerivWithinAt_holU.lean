-- Prove2me | Theorems.hex_9e.hex_d5.Thm_hasDerivWithinAt_holU
-- name    : hasDerivWithinAt_holU
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:27:23.577451+00:00
-- url     : https://prove2.me/theorems/9ed551ae-806b-5f26-8a6a-948ac183c341
-- title:
--   has Deriv Within At hol U: has Deriv Within At hol U
-- statement:
--   The derivative of `r ↦ U_r`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L846-L850
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L846-L850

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

theorem hasDerivWithinAt_holU (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) :
    HasDerivWithinAt (holU G k) (star ((-(I * k ^ 2 / 2)) •
      (star (holR G k r) * holV G k r * holA G k r * holR G k r))) (Ico 0 1) r := by sorry
