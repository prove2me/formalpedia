-- Prove2me | Theorems.hex_57.hex_86.Thm_PiPower_fractionalDigit_eq_digits
-- name    : PiPower.fractionalDigit_eq_digits
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T07:34:07.018484+00:00
-- url     : https://prove2.me/theorems/578680d7-2fec-5697-8d3b-98c37fab4f24
-- title:
--   The floor difference equals the digit of the fractional part
-- statement:
--   For every real $x$, integer base $b\ge2$, and index $k\ge0$, the difference $\lfloor b^{k+1}x\rfloor-b\lfloor b^k x\rfloor$ equals the digit at index $k$ in the standard base-$b$ expansion of the fractional part of $x$.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchDigitChanges.lean#L41-L60

import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Mathlib
open Filter PiPower

theorem PiPower.fractionalDigit_eq_digits (x : ℝ) {b : ℕ} [NeZero b] (hb : 2 ≤ b) (k : ℕ) :
    fractionalDigit x b k = ((Real.digits (Int.fract x) b k).val : ℤ) := by sorry
