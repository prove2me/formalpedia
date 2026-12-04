-- Prove2me | Theorems.hex_b8.hex_07.Thm_PiPower_power_bound
-- name    : PiPower.power_bound
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:00:10.411484+00:00
-- url     : https://prove2.me/theorems/b807b90a-c53c-5530-90c9-d7ff6cb7f03e
-- title:
--   A lower bound for approximation of pi by fractions with power denominators
-- statement:
--   Fix $b\ge2$ and $\varepsilon>0$. For all sufficiently large $n$ and every integer $p$, $$|\pi-p/b^n|>(b^n)^{-(1+\varepsilon)}.$$
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/Main.lean#L16-L19

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
open Filter
open scoped Topology BigOperators
open PiNormality PiPower

theorem PiPower.power_bound (b : ℕ) (hb : 2 ≤ b) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℤ,
      ((b ^ n : ℕ) : ℝ) ^ (-(1 + ε)) < |Real.pi - (p : ℝ) / (b ^ n : ℕ)| := by sorry
