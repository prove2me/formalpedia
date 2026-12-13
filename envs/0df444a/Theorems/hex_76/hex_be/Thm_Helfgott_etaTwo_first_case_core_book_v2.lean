-- Prove2me | Theorems.hex_76.hex_be.Thm_Helfgott_etaTwo_first_case_core_book_v2
-- name    : Helfgott.etaTwo_first_case_core_book_v2
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T03:24:11.880852+00:00
-- url     : https://prove2.me/theorems/76beb2bb-11c3-5e21-8b7b-659029e82e6d
-- title:
--   [H,(11.11)] first case, raw first-choice bound in terms of $\delta_0q$, $\varphi(q)$, `Rbook`
-- statement:
--   ## [H, (11.11)]: Theorem 3.1.1, first case, raw first-choice bound
--
--   Let $x\ge 2.16\cdot10^{20}$, $2\alpha\equiv a/q+\delta/x\pmod1$ with $(a,q)=1$, $q\le\tfrac34x^{2/3}$, $|\delta|/x\le 1/(q\cdot\tfrac34x^{2/3})$, and $q\le x^{1/3}/6$. Write $\delta_0=\max(2,|\delta|/4)$ and $t=\delta_0q$ ([H]'s $\delta_0$, twice the `max 1 (|\delta|/8)` of the book statement). Then
--   $$\|S_{\eta_2}(\alpha,x)\|\ \le\ \frac{(R_{x,t}\log t+0.8764)\,x}{\sqrt{\delta_0\,\varphi(q)}}+\frac{2.511\,x}{\sqrt t}+\frac{2x}{t}\Big(\tfrac{q}{\varphi(q)}\big(\tfrac{13}4\log t+7.82\big)+13.66\log t+37.55\Big)+3.8\,x^{5/6},$$
--   with $R_{x,t}$ the platform constant `Rbook x t` and $\varphi$ = `Nat.totient`. This is exactly the first conjunct of [H, Theorem 3.1.1] as formalised in the repository (`theorem_3_1_1` of `PointwiseBound.lean`, first branch, which is `theorem_3_1_1_first` of `FirstChoiceFinal.lean` after inlining `Cxt`, `delta0`, `R`, `L`).
--
--   **Proof content.** The whole first-choice Vaughan decomposition of [H, §6.3.1, (6.63)] and §6.4: `norm_S_le_parts` (Vaughan split), the Type I estimates (`FirstChoiceTypeI*`) and Type II estimates (`FirstChoiceTypeII*`), with the corrected constants $0.8764$ (for [H]'s $0.5$) and $3.8\,x^{5/6}$ (for [H]'s $3.36\,x^{5/6}$).
--
--   Source: `calr3/ternary-goldbach`, `TernaryGoldbach/MinorArcs/PointwiseBound.lean` (theorem `theorem_3_1_1`, first conjunct) and `TernaryGoldbach/MinorArcs/FirstChoiceFinal.lean` (`theorem_3_1_1_first`).
-- source:
--   calr3/ternary-goldbach TernaryGoldbach/MinorArcs/PointwiseBound.lean theorem_3_1_1 (first conjunct)

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem etaTwo_first_case_core_book_v2 (x δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hx : 2.16e20 ≤ x)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / x : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ 3 / 4 * x ^ (2 / 3 : ℝ))
    (hδ : |δ / x| ≤ 1 / ((q : ℝ) * (3 / 4 * x ^ (2 / 3 : ℝ))))
    (hqT : (q : ℝ) ≤ x ^ (1 / 3 : ℝ) / 6) :
    ‖coordinatedExpSum etaTwo x α‖ ≤
      (Rbook x (max 2 (|δ| / 4) * (q : ℝ)) * Real.log (max 2 (|δ| / 4) * (q : ℝ)) + 0.8764) /
          √(max 2 (|δ| / 4) * (Nat.totient q : ℝ)) * x +
        2.511 * x / √(max 2 (|δ| / 4) * (q : ℝ)) +
        2 * x / (max 2 (|δ| / 4) * (q : ℝ)) *
          ((q : ℝ) / (Nat.totient q : ℝ) * (13 / 4 * Real.log (max 2 (|δ| / 4) * (q : ℝ)) + 7.82) +
            13.66 * Real.log (max 2 (|δ| / 4) * (q : ℝ)) + 37.55) +
        3.8 * x ^ (5 / 6 : ℝ) := by sorry

end Helfgott
