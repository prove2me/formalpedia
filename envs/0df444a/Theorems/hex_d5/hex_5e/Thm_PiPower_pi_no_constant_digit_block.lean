-- Prove2me | Theorems.hex_d5.hex_5e.Thm_PiPower_pi_no_constant_digit_block
-- name    : PiPower.pi_no_constant_digit_block
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:00:05.462925+00:00
-- url     : https://prove2.me/theorems/d55ecb3a-d138-5563-8400-2889101dcfb1
-- title:
--   No late constant digit block of proportional length in pi
-- statement:
--   Fix $b\ge2$ and $\varepsilon>0$. For every sufficiently large starting index $n$, the fractional digits of $\pi$ from index $n$ up to but excluding $\lfloor(1+\varepsilon)n\rfloor$ do not all coincide.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/Main.lean#L104-L107

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
open Filter
open scoped Topology BigOperators
open PiNormality PiPower

theorem PiPower.pi_no_constant_digit_block (b : ℕ) (hb : 2 ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ¬ ∀ j < ⌊(1+ε)*n⌋₊ - n,
      fractionalDigit Real.pi b (n+j) = fractionalDigit Real.pi b n := by sorry
