-- Prove2me | Theorems.hex_b7.hex_0f.Thm_LefebvreVariations_zeta3_over_pi3_not_rational_denominator_le_100000
-- name    : LefebvreVariations.zeta3_over_pi3_not_rational_denominator_le_100000
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:19:10.736381+00:00
-- url     : https://prove2.me/theorems/b70f407d-3c67-42ed-bd47-48776c11dbc2
-- title:
--   Lefebvre's variations, No. 295 — on a theme by Apéry: the ratio zeta(3) over pi cubed is not a rational number with denominator at most 100000
-- statement:
--   The ratio $\zeta(3)/\pi^3$ is not equal to any rational $a/b$ with $1\le b\le 100000$:
--   $$\frac{\zeta(3)}{\pi^3}\neq\frac ab\qquad(a\in\mathbb{Z},\ 1\le b\le 10^5).$$
--
--   Whether $\zeta(3)/\pi^3$ is irrational is open (for even arguments $\zeta(2k)/\pi^{2k}$ is rational). Numerically $\zeta(3)/\pi^3=0.0387681796029167\ldots=[0;25,1,3,1,6,3,1,1,2,\dots]$ with convergent denominators $1,25,26,103,129,877,2760,3637,6397,16431,22828,244711,\dots$, so the closest rational with $b\le 10^5$ is $885/22828$, at distance about $10^{-10}$.
--
--   **Formalization Note** $\zeta(3)$ is `(riemannZeta 3).re` and the denominator bound is on the integer $b>0$, as in the parent. A proof needs a rigorous enclosure of $\zeta(3)/\pi^3$ to about $10^{-11}$.
--
--   **Why this is a variation.** Variation of the open platform problem zeta3_over_pi3_irrational. It rules out rational values with denominator up to 10^5, a first finite quantitative case of the irrationality question. A partial result in the direction of the parent (not a proof of irrationality), finitely checkable by a rigorous enclosure of the real number.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   Parent: the open irrationality of zeta(3)/pi^3 (R. Apery 1979 proved zeta(3) irrational; Euler: zeta(2k)/pi^(2k) rational; cited from memory). The continued fraction and the margin were computed independently in python with 80-digit Euler-Maclaurin summation and Machin's formula for pi. The statement follows the platform theorem zeta3_over_pi3_irrational.

import Mathlib

set_option autoImplicit false

namespace LefebvreVariations
theorem zeta3_over_pi3_not_rational_denominator_le_100000 (a b : ℤ) (hb : 0 < b)
    (h : b ≤ 100000) :
    (riemannZeta 3).re / Real.pi ^ 3 ≠ (a : ℝ) / b := by sorry
end LefebvreVariations
