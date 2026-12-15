-- Prove2me | Theorems.hex_a0.hex_61.Thm_Helfgott_etaTwo_first_case_core_book_v2_gamma
-- name    : Helfgott.etaTwo_first_case_core_book_v2_gamma
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-10T01:47:17.024925+00:00
-- url     : https://prove2.me/theorems/a0612298-42b2-5e1f-9a86-8a85d54aa792
-- statement:
--   Corrected version of ``Helfgott.etaTwo_first_case_core_book_v2`` using the true Euler--Mascheroni constant package.
--
--   This is the raw first-choice bound underlying Theorem 3.1.1 (first case) of Helfgott's ternary-Goldbach proof. For $x \ge 2.16\times10^{20}$ with a rational approximation $\alpha \approx a/q$ and $q \le x^{1/3}/6$,
--
--   $$\|S_{\eta_2}(\alpha,x)\| \le \frac{A_x(t)\sqrt{x}}{\sqrt{t\,\varphi(q)}} + \frac{2.511x}{\sqrt{t}} + \frac{2x}{t}\Big(\frac{q}{\varphi(q)}L(t)+M(t)\Big) + 3.8x^{5/6},$$
--
--   where $t=\max(2,|\delta|/4)q$ and $A_x(t)=R_x(t)\log t+0.8764$. This node is the corrected analogue built from ``Helfgott_MinorTotalNumericsGamma`` (true $\gamma$), so it is compatible with the corrected $g_x$ assembly.

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_4d.hex_57.Def_Helfgott_MinorTotalNumericsGamma
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem etaTwo_first_case_core_book_v2_gamma (x δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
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
