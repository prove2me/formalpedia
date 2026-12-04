-- Prove2me | Theorems.hex_66.hex_cc.Thm_PiPower_pi_other_digit_density
-- name    : PiPower.pi_other_digit_density
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:00:13.675228+00:00
-- url     : https://prove2.me/theorems/66cc2e04-39e2-577d-b54f-127a45449518
-- title:
--   Superlogarithmically many deviations from each fixed digit of pi
-- statement:
--   In every integer base $b\ge2$, fix an integer $d$. The number of fractional digits different from $d$ among the first $N$ digits of $\pi$, divided by $\log N$, tends to infinity.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/Main.lean#L113-L115

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
open Filter
open scoped Topology BigOperators
open PiNormality PiPower

theorem PiPower.pi_other_digit_density (b : ℕ) (hb : 2 ≤ b) (d : ℤ) :
    Tendsto (fun n : ℕ => (otherDigitCount Real.pi b d n : ℝ) / Real.log n) atTop atTop := by sorry
