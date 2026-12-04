-- Prove2me | Theorems.hex_b4.hex_f3.Thm_PiPower_other_digit_density
-- name    : PiPower.other_digit_density
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T07:34:13.494495+00:00
-- url     : https://prove2.me/theorems/b4f36dfb-64e8-5d83-a09d-fd86ee9e0c1f
-- title:
--   Exceptions to any fixed digit outgrow the logarithm under the scaled bound
-- statement:
--   Let $x$ satisfy the scaled approximation bound for an integer base $b\ge2$. For every integer $d$, the number of indices $0\le k<N$ at which the digit differs from $d$, divided by $\log N$, tends to infinity.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchDigitChanges.lean#L215-L225

import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Mathlib
open Filter PiPower

theorem PiPower.other_digit_density {x : ℝ} {b : ℕ} (hb : 2 ≤ b) (hx : ScaledBound x b) (d : ℤ) :
    Tendsto (fun n : ℕ => (otherDigitCount x b d n : ℝ)/Real.log n) atTop atTop := by sorry
