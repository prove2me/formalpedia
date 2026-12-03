-- Prove2me | Theorems.hex_5a.hex_c0.Thm_Normal_isNormalReal_of_simpleNormal_pow
-- name    : Normal.isNormalReal_of_simpleNormal_pow
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-02T22:07:34.815572+00:00
-- url     : https://prove2.me/theorems/5ac0dd91-1017-5659-9301-1fb015bececa
-- title:
--   Pillai's criterion from simple normality in every positive power of a base
-- statement:
--   Let $x\ge0$ and let $b\ge2$ be an integer. Suppose that for every $m\ge1$, writing $B=b^m$, every digit $d<B$ occurs with limiting frequency $1/B$ in the sequence $\lfloor xB^j\rfloor\bmod B$ for $j=0,1,\dots$. Then every length-$r$ word over the base-$b$ alphabet occurs with limiting frequency $b^{-r}$ among all starting positions in the fractional expansion of $x$, counting overlaps. The hypothesis includes the units digit at $j=0$; replacing it by the next fractional digit at the end of a prefix changes the count by at most one.
-- source:
--   J. E. Maxfield, A short proof of Pillai's theorem on normal numbers, Pacific J. Math. 2 (1952), Theorem 1 (sufficiency), https://msp.org/pjm/1952/2-1/pjm-v2-n1-p04-s.pdf . Here normality is stated in its equivalent overlapping-block form.

import Mathlib
import Definitions.hex_ef.hex_41.Def_Normal_Core

namespace Normal

theorem isNormalReal_of_simpleNormal_pow (x : ℝ) (hx : 0 ≤ x) (b : ℕ) (hb : 2 ≤ b)
    (h : ∀ (k d : ℕ), d < b ^ (k + 1) →
      Filter.Tendsto (fun n : ℕ =>
        ((Finset.range n).filter (fun j =>
          Nat.floor (x * ((b ^ (k + 1) : ℕ) : ℝ) ^ j) % (b ^ (k + 1)) = d)).card / (n : ℝ))
        Filter.atTop (nhds (1 / ((b ^ (k + 1) : ℕ) : ℝ)))) :
    IsNormalReal b x := by sorry

end Normal
