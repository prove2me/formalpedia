-- Prove2me | Theorems.hex_8d.hex_3e.Thm_Helfgott_etaStar_char_assembly_book
-- name    : Helfgott.etaStar_char_assembly_book
-- status  : Disproved
-- author  : @Barry_Wu
-- created : 2026-12-08T14:22:59.212566+00:00
-- url     : https://prove2.me/theorems/8d3e4348-7fd4-554c-8659-c06b21e55e62
-- title:
--   Numerical assembly: character-expansion inputs give $\le 0.0121\,x/49$
-- statement:
--   ## Numerical assembly of the character-expansion bound
--
--   Let $x\ge49\cdot10^{25}$, $y=x/49$, and $1\le q\le 3\cdot10^5$. Let $D,E,\|M\|\ge0$ be the character-expansion inputs:
--   - $D$ bounds the non-coprime contribution;
--   - $E$ bounds the non-principal twisted character sums;
--   - $\|M\|$ bounds the principal-character main term.
--
--   Suppose the following input bounds hold:
--   $$\frac{\|M\|}{\varphi(q)}\;\le\;0.01125\,y,\qquad E\;\le\;(1.4874\cdot10^{-6}+10^{-17})\,y,\qquad D\;\le\;2\cdot10^{-9}\,y.$$
--   (These are supplied by `sum_noncoprime_le_book` for $D$, by `cor_7_1_3_book` for $E$, and by `norm_fourier_etaU_le_book` together with the totient lower bound $\varphi(q)\ge q/5.53$ for $\|M\|/\varphi(q)$.) Equivalently, with $\varphi(q)\ge q/5.53$, we encode the first as $\|M\|\le0.01125\cdot5.53\,y$ and record $\varphi(q)\ge q/5.53$ as $q\le5.53\,\varphi(q)$.
--
--   Then the character-expansion total satisfies
--   $$D+\frac{\|M\|}{\varphi(q)}+\sqrt q\,(E+D)\;\le\;0.0121\,\frac{x}{49}=0.0121\,y.$$
--
--   **Role.** This node isolates the *purely numerical* final step of the base gap: substituting the individual analytic bounds into the character-expansion inequality $D+\|M\|/\varphi(q)+\sqrt q\,(E+D)$ and running the arithmetic to the constant $0.0121$. It contains no analytic input — every analytic fact is a hypothesis — only the assembly. In Lean this is a `nlinarith`/`linarith` computation using $q\le3\cdot10^5$ (so $\sqrt q\le\sqrt{300000}$), $\sqrt{300000}\cdot(1.4874\cdot10^{-6}+2\cdot10^{-9})\approx8.147\cdot10^{-4}$, and $0.01125+0.000815\le0.0121$.
--
--   Source: `calr3/ternary-goldbach`, `TernaryGoldbach/MinorArcs/BaseGap2.lean` `norm_S_etaStar_le_gap`, final numerical step (lines ~380–401); two-sided AddCircle normalisation.
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/MinorArcs/BaseGap2.lean norm_S_etaStar_le_gap final numerical step

import Mathlib.Tactic
open scoped BigOperators

namespace Helfgott

theorem etaStar_char_assembly_book (x : ℝ) (hx : (49 : ℝ) * 10 ^ 25 ≤ x) (y : ℝ)
    (hy : y = x / 49)
    (q : ℕ) (hq : 1 ≤ q) (hqle : (q : ℝ) ≤ 300000)
    (hφ : (q : ℝ) ≤ 5.53 * q.totient)
    (M : ℂ) (E D : ℝ)
    (hM : ‖M‖ ≤ (0.01125 * (5.53 : ℝ)) * y)
    (hE : E ≤ (1.4874e-6 + 1e-17) * y)
    (hD : D ≤ 2e-9 * y)
    (hD0 : 0 ≤ D) (hE0 : 0 ≤ E) (hy0 : 0 < y) :
    D + ‖M‖ / q.totient + Real.sqrt q * (E + D) ≤ 0.0121 * (x / 49) := by sorry

end Helfgott
