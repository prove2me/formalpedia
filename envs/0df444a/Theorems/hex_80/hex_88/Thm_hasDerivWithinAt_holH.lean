-- Prove2me | Theorems.hex_80.hex_88.Thm_hasDerivWithinAt_holH
-- name    : hasDerivWithinAt_holH
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:00:45.535129+00:00
-- url     : https://prove2.me/theorems/8088ce36-daec-5ff6-9b1c-588a156604fe
-- title:
--   has Deriv Within At hol H: has Deriv Within At hol H
-- statement:
--   `∂_r H_r = -(ik²/2) R_r^* V_r A_r R_r`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L781-L805
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L781-L805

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

theorem hasDerivWithinAt_holH (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) :
    HasDerivWithinAt (holH G k)
      ((-(I * k ^ 2 / 2)) • (star (holR G k r) * holV G k r * holA G k r * holR G k r))
      (Ico 0 1) r := by sorry
