-- Prove2me | Theorems.hex_69.hex_e3.Thm_Helfgott_etaStar_char_assembly2_book
-- name    : Helfgott.etaStar_char_assembly2_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T14:59:59.066176+00:00
-- url     : https://prove2.me/theorems/69e33a58-6793-526e-8337-cebdb27c94b9
-- title:
--   Numerical assembly v2: character-expansion inputs give $\le 0.0121\,x/49$
-- statement:
--   ## Numerical assembly of the character-expansion bound (v2)
--
--   Let $x\ge49\cdot10^{25}$, $y=x/49$, and $1\le q\le 3\cdot10^5$. Let $D,E,\|M\|\ge0$ be the character-expansion inputs:
--   - $D$ bounds the non-coprime contribution;
--   - $E$ bounds the non-principal twisted character sums;
--   - $\|M\|/\varphi(q)$ bounds the principal-character main term.
--
--   Suppose the following input bounds hold:
--   $$\frac{\|M\|}{\varphi(q)}\;\le\;0.01125\,y,\qquad E\;\le\;(1.4874\cdot10^{-6}+10^{-17})\,y,\qquad D\;\le\;2\cdot10^{-9}\,y.$$
--
--   Then the character-expansion total satisfies
--   $$D+\frac{\|M\|}{\varphi(q)}+\sqrt q\,(E+D)\;\le\;0.0121\,\frac{x}{49}=0.0121\,y.$$
--
--   **Proof sketch.** Use $\sqrt q\le\sqrt{3\cdot10^5}\le548$. Then
--   $$D+\frac{\|M\|}{\varphi(q)}+\sqrt q\,(E+D)\;\le\;y\bigl(2\cdot10^{-9}+0.01125+548\cdot1.4874\cdot10^{-6}+548\cdot2\cdot10^{-9}\bigr)\le0.0121\,y.$$
--   The constant $548\cdot1.4874\cdot10^{-6}\approx8.15\cdot10^{-4}$ and $548\cdot2\cdot10^{-9}\approx1.1\cdot10^{-6}$; the total $0.01125+0.000815+0.0000011+2\cdot10^{-9}\approx0.01207\le0.0121$.
--
--   **Role.** Isolates the *purely numerical* final step of the base gap: no analytic input, only the assembly. The hypothesis $\|M\|/\varphi(q)\le0.01125\,y$ is supplied by `norm_fourier_etaU_le_book` together with the lower displacement bound $|\delta|\ge600000/(49q)$.
--
--   Source: `calr3/ternary-goldbach`, `TernaryGoldbach/MinorArcs/BaseGap2.lean` `norm_S_etaStar_le_gap`, final numerical step (lines ~380–401).
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/MinorArcs/BaseGap2.lean norm_S_etaStar_le_gap final numerical step

import Mathlib.Tactic
open scoped BigOperators

namespace Helfgott

theorem etaStar_char_assembly2_book (x : ℝ) (hx : (49 : ℝ) * 10 ^ 25 ≤ x) (y : ℝ)
    (hy : y = x / 49)
    (q : ℕ) (hq : 1 ≤ q) (hqle : (q : ℝ) ≤ 300000)
    (M : ℂ) (E D : ℝ)
    (hMdiv : ‖M‖ / q.totient ≤ 0.01125 * y)
    (hE : E ≤ (1.4874e-6 + 1e-17) * y)
    (hD : D ≤ 2e-9 * y)
    (hD0 : 0 ≤ D) (hE0 : 0 ≤ E) (hy0 : 0 < y) :
    D + ‖M‖ / q.totient + Real.sqrt q * (E + D) ≤ 0.0121 * (x / 49) := by sorry

end Helfgott
