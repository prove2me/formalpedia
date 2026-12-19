-- Prove2me | Theorems.hex_55.hex_89.Thm_PriorAgnosticAgg_minTight_S1
-- name    : PriorAgnosticAgg.minTight_S1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:35:00.345506+00:00
-- url     : https://prove2.me/theorems/5589a3b6-a6ea-526d-8d24-056c52e50b7a
-- title:
--   Min-aggregator certificate inequality $S_1\ge0$
-- statement:
--   **Polynomial inequality for the min-aggregator certificate ($S1$).** Let
--   $$\varphi(x)=\tfrac{612061}{500000}-\tfrac{2039929}{500000}x+\tfrac{177413}{40000}x^2-\tfrac{987823}{500000}x^3$$
--   be the cubic Lagrange multiplier used to bound the worst-case regret of $\min(x_1,x_2)$ on general information structures. For all $0\le a\le b\le1$,
--   $$S_1(a,b)=\tfrac{301}{1000}-(1-a)^2+\varphi(a)(1-a)+\varphi(b)(1-b)\ \ge\ 0.$$
--
--   This is the condition at posterior $q=1$ for the minimum $\min(a,b)=a$, in the multiplier certificate $R_{\mathrm{Gen}}(f)\le V$ with level $V=\tfrac{301}{1000}$. The multiplier is a rounded optimal cubic, and the inequality is tight to about $2\times10^{-5}$: its minima lie near $a=b\approx0.362$, $a=b\approx0.758$ (for $S_0$) and near $(0.364,0.760)$ (for $S_1$).
--
--   **Formalization Note.** The statement writes $\varphi$ out explicitly; the variables are $a=x_1\le b=x_2$.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures; certificate for the min aggregator (auxiliary inequality)

import Mathlib

namespace PriorAgnosticAgg
theorem minTight_S1 (a b : ℝ) (h0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    0 ≤ ((301/1000:ℝ) - (1 - a) ^ 2 + ((612061/500000:ℝ) + (-2039929/500000:ℝ) * a + (177413/40000:ℝ) * a ^ 2 + (-987823/500000:ℝ) * a ^ 3) * (1 - a) + ((612061/500000:ℝ) + (-2039929/500000:ℝ) * b + (177413/40000:ℝ) * b ^ 2 + (-987823/500000:ℝ) * b ^ 3) * (1 - b)) := by sorry
end PriorAgnosticAgg
