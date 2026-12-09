-- Prove2me | Theorems.hex_c9.hex_59.Thm_Helfgott_etaTwo_gx_first_case_book
-- name    : Helfgott.etaTwo_gx_first_case_book
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-09T01:28:02.380246+00:00
-- url     : https://prove2.me/theorems/c9591c5b-7be5-59e7-9ba7-23b88e08d7e0
-- title:
--   Theorem 3.1.1, first case: $q\le x^{1/3}/6\Rightarrow\|S_{\eta_2}(\alpha,x)\|\le g_x(r_\alpha)\,x$
-- statement:
--   ## Theorem 3.1.1, first case, in terms of $r_\alpha$
--
--   Let $x\ge2.16\cdot10^{20}$, $\alpha\in\mathbb R/\mathbb Z$, and suppose
--   $$2\alpha\equiv\frac aq+\frac{\delta}{x}\pmod 1,\quad (a,q)=1,\quad q\le\tfrac34 x^{2/3},\quad \frac{|\delta|}{x}\le\frac{1}{q\cdot\tfrac34 x^{2/3}},$$
--   with $q\le x^{1/3}/6$. Write $r_\alpha=\max(1,|\delta|/8)q$, and assume $r_\alpha\ge670$. Then
--   $$\|S_{\eta_2}(\alpha,x)\|\;\le\;g_x(r_\alpha)\,x.$$
--
--   **Role.** This is [H, (11.11)]: the first case of [H, Theorem 3.1.1], restated through $q/\varphi(q)<\digamma(r_\alpha)$ (Lemma C.2.2) so that the bound depends on $r_\alpha$ rather than on $q$ and $\delta$ separately.
--
--   **Proof content.** Theorem 3.1.1 (Parts I, Chs. 3–6): Vaughan's decomposition of $\Lambda$, Type I and Type II estimates, and the numerical constant $0.8764$ (a correction of [H]'s $0.5$; see `NOTES.md`).
--
--   Source: `calr3/ternary-goldbach`, `TernaryGoldbach/MinorArcs/PointwiseBound.lean` theorem `theorem_3_1_1` (first conjunct) and `TernaryGoldbach/MinorArcs/GBound.lean` theorem `norm_S_eta2_le_gx`.
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/MinorArcs/GBound.lean norm_S_eta2_le_gx; PointwiseBound.lean theorem_3_1_1 (first case)

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem etaTwo_gx_first_case_book (z δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hz : 2.16e20 ≤ z)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ 3 / 4 * z ^ (2 / 3 : ℝ))
    (hδ : |δ / z| ≤ 1 / ((q : ℝ) * (3 / 4 * z ^ (2 / 3 : ℝ))))
    (hqT : (q : ℝ) ≤ z ^ (1 / 3 : ℝ) / 6)
    (hr : 670 ≤ max 1 (|δ| / 8) * (q : ℝ)) :
    ‖coordinatedExpSum etaTwo z α‖ ≤ gxbook z (max 1 (|δ| / 8) * (q : ℝ)) * z := by sorry

end Helfgott
