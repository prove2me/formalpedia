-- Prove2me | Theorems.hex_67.hex_78.Thm_PiPower_change_density
-- name    : PiPower.change_density
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T07:34:15.600184+00:00
-- url     : https://prove2.me/theorems/6778d650-d40d-53bb-8bc5-0d13079f4663
-- title:
--   Digit changes grow faster than the logarithm under the scaled bound
-- statement:
--   Let $x$ satisfy the scaled approximation bound for an integer base $b\ge2$. If $C(N)$ counts adjacent unequal pairs whose first digit has index $k<N$, then $C(N)/\log N$ tends to infinity.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchDigitChanges.lean#L211-L213

import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Mathlib
open Filter PiPower

theorem PiPower.change_density {x : ℝ} {b : ℕ} (hb : 2 ≤ b) (hx : ScaledBound x b) :
    Tendsto (fun n : ℕ => (changeCount x b n : ℝ)/Real.log n) atTop atTop := by sorry
