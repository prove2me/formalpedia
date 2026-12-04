-- Prove2me | Theorems.hex_c0.hex_3c.Thm_PiPower_run_approximation
-- name    : PiPower.run_approximation
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T10:01:33.995881+00:00
-- url     : https://prove2.me/theorems/c03c0ed2-266a-5a59-9f5f-f4fb4f84f16c
-- title:
--   A rational approximation from a block of equal digits
-- statement:
--   Let $b\ge 2$. If $l>0$ consecutive base-$b$ digits of a real number $x$, starting at position $n$, are equal, then some integer $p$ satisfies $|x-p/((b-1)b^n)|\le b^{-(n+l)}$. The denominator depends on the starting position, while each additional equal digit improves the error bound.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchDigitChanges.lean#L62-L87

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
open Filter
open scoped Topology BigOperators
open PiNormality PiPower

theorem PiPower.run_approximation {x : ℝ} {b : ℕ} (hb : 2 ≤ b) {n l : ℕ} (hl : 0 < l)
    {d : ℤ} (hr : ∀ j < l, fractionalDigit x b (n+j) = d) :
    ∃ p : ℤ, |x - (p : ℝ) / (((b : ℝ)-1)*(b : ℝ)^n)| ≤ 1/(b : ℝ)^(n+l) := by sorry
