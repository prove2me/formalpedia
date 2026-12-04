-- Prove2me | Theorems.hex_7e.hex_bc.Thm_PiPower_no_constant_digit_block
-- name    : PiPower.no_constant_digit_block
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T07:34:13.494687+00:00
-- url     : https://prove2.me/theorems/7ebc53d3-17e7-5ced-b2e7-3db7f642696a
-- title:
--   The scaled approximation bound excludes long constant digit blocks
-- statement:
--   Fix an integer base $b\ge2$ and a real $x$ satisfying the scaled approximation bound. For each $\varepsilon>0$, for all sufficiently large $n$, the digits with zero-based indices from $n$ up to but excluding $\lfloor(1+\varepsilon)n\rfloor$ cannot all coincide.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchDigitChanges.lean#L108-L120

import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Mathlib
open Filter PiPower

theorem PiPower.no_constant_digit_block {x : ℝ} {b : ℕ} (hb : 2 ≤ b) (hx : ScaledBound x b)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ¬ ∀ j < ⌊(1+ε)*n⌋₊ - n,
      fractionalDigit x b (n+j) = fractionalDigit x b n := by sorry
