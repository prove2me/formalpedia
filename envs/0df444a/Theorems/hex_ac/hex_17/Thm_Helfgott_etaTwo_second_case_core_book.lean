-- Prove2me | Theorems.hex_ac.hex_17.Thm_Helfgott_etaTwo_second_case_core_book
-- name    : Helfgott.etaTwo_second_case_core_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T03:16:38.032533+00:00
-- url     : https://prove2.me/theorems/ac17c2c1-f6ae-5e65-8279-b952ef3e4901
-- title:
--   Theorem 3.1.1, second case, in the variable $T=x^{1/3}$: $\|S_{\eta_2}\|\le 1.4341\,T^{5/2}(\log T)^{3/2}+3702\,T^2\log T$
-- statement:
--   ## Theorem 3.1.1, second case, in the variable $T=x^{1/3}$
--
--   Let $T\ge 6\cdot10^6$ (i.e. $x=T^3\ge 2.16\cdot10^{20}$), $\alpha\in\mathbb R/\mathbb Z$, and suppose
--   $$2\alpha\equiv\frac aq+\frac{\delta}{T^3}\pmod 1,\quad (a,q)=1,\quad q\le\tfrac34T^2,\quad \frac{|\delta|}{T^3}\le\frac{1}{q\cdot\frac34T^2},$$
--   with $q>T/6$. Then
--   $$\|S_{\eta_2}(\alpha,T^3)\|\ \le\ 1.4341\,T^{5/2}(\log T)^{3/2}+3702\,T^2\log T .$$
--
--   **Equivalent book form.** Since $\log x=3\log T$ and $x^{5/6}=T^{5/2}$, $x^{2/3}=T^2$, and $1.4341=0.276\cdot3^{3/2}$, $3702=1234\cdot3$, this is exactly
--   $$\|S_{\eta_2}(\alpha,x)\|\le 0.276\,x^{5/6}(\log x)^{3/2}+1234\,x^{2/3}\log x,$$
--   i.e. the second conjunct of [H, Theorem 3.1.1] ([H, §6.3.2]).
--
--   **Proof content.** Re-approximate $2\alpha$ with $Q_0=T^2/349$ (`exists_approx2`) and split as `second_case_split`: (a) $q'>T/6$ (Type II via (6.38)/(6.39)); (b) $q'\le T/6$, $|\delta'|>8$, $|\delta'|q'>8T/6$ (Type II via (6.41)); (c) the bridge case, where the *first* case of the theorem is applied to $a'/q'$ and yields $1.434\,T^{5/2}(\log T)^{3/2}$.
--
--   Source: `calr3/ternary-goldbach`, `TernaryGoldbach/MinorArcs/SecondFinal.lean` theorem `theorem_3_1_1_second`, files `SecondChoice.lean`, `SecondBridge.lean`, `SecondTypeI1/2.lean`, `SecondTypeIIa/b.lean`.
-- source:
--   calr3/ternary-goldbach TernaryGoldbach/MinorArcs/SecondFinal.lean theorem_3_1_1_second

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem etaTwo_second_case_core_book (T δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hT : 6e6 ≤ T)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / (T ^ 3) : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ 3 / 4 * T ^ 2)
    (hδ : |δ / (T ^ 3)| ≤ 1 / ((q : ℝ) * (3 / 4 * T ^ 2)))
    (hqT : T / 6 < (q : ℝ)) :
    ‖coordinatedExpSum etaTwo (T ^ 3) α‖ ≤
      1.4341 * (T ^ 2 * √T) * (Real.log T * √(Real.log T)) + 3702 * Real.log T * T ^ 2 := by sorry

end Helfgott
