-- Prove2me | Theorems.hex_59.hex_fb.Thm_PriorAgnosticAgg_exp6_tail_sq_le
-- name    : PriorAgnosticAgg.exp6_tail_sq_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:57:37.604547+00:00
-- url     : https://prove2.me/theorems/59fbda28-3a83-55f1-88ab-a1e12b24ebd7
-- title:
--   Tail-branch inequality for the exponential mean $M_6$
-- statement:
--   **Tail-branch inequality for the exponential mean $M_6$.** For $a,b\in[0,1]$ let
--   $$V(a,b)=a^4+b^4+\tfrac18+(a-\tfrac12)^4+(b-\tfrac12)^4 .$$
--   Write $d=a-b$, $T=3d$, and
--   $$D=1+2T+2T^2+\tfrac43T^3 .$$
--   If $0\le b$, $a\le1$ and $d\ge\tfrac25$, then
--   $$\Bigl(\frac{a+b}2+\frac16\Bigl(T-\tfrac{6931}{10000}+\frac1D\Bigr)\Bigr)^2\ \le\ V(a,b).$$
--
--   The left-hand base is an upper bound for the exponential mean
--   $$M_6(a,b)=\tfrac16\log\frac{e^{6a}+e^{6b}}2=\frac{a+b}2+\tfrac16\log\cosh(3d),$$
--   valid for every $d\ge0$. It comes from $\log\cosh T=T-\log2+\log\bigl(1+e^{-2T}\bigr)$, with $\log2>0.6931$, $\log(1+x)\le x$ and $e^{2T}\ge D$. The inequality is therefore the large-gap half of the estimate $M_6^2\le V$. That estimate is the low-state ($q=0$) half of a multiplier certificate for general-minimax aggregation (Section 4.2, minimax value $\tfrac14$).
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib

namespace PriorAgnosticAgg
theorem exp6_tail_sq_le (a b : ℝ) (hb : 0 ≤ b) (ha : a ≤ 1) (hd : 2 / 5 ≤ a - b) :
    ((a + b) / 2 + (3 * (a - b) - 6931 / 10000 +
      1 / (1 + 2 * (3 * (a - b)) + 2 * (3 * (a - b)) ^ 2 + 4 / 3 * (3 * (a - b)) ^ 3)) / 6) ^ 2
      ≤ a ^ 4 + b ^ 4 + 1 / 8 + (a - 1 / 2) ^ 4 + (b - 1 / 2) ^ 4 := by sorry
end PriorAgnosticAgg
