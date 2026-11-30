-- Prove2me | Theorems.hex_4c.hex_a6.Thm_FoundationsML_MultiClass_margin_inverse_scale_plugin_bound
-- name    : FoundationsML.MultiClass.margin_inverse_scale_plugin_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:06:38.909623+00:00
-- url     : https://prove2.me/theorems/4ca6c22b-0829-5576-b7d9-32b8e73931a3
-- title:
--   Plugging $\delta=H_f^{-1}(R_n)\wedge1$ into the Theorem 4 bound gives $9R_n/\delta$ (Koltchinskii–Panchenko)
-- statement:
--   This is the deterministic step behind the corollary of Koltchinskii and Panchenko's Theorem 4, the bound with the $9R_n(\mathcal F)/\delta$ term.
--
--   Their Theorem 4 bounds $|P_n\{f\le0\}-P\{f\le0\}|$, with probability at least $1-4e^{-2t^2}$, by
--   $$
--   \inf_{\delta\in(0,1]}\Big[p(\delta)+\Delta_n(\mathcal F;\delta)\Big]+\frac t{\sqrt n},\qquad \Delta_n(\mathcal F;\delta)=\frac8\delta R_n(\mathcal F)+\Big(\frac{\log\log_2(2\delta^{-1})}{n}\Big)^{1/2},
--   $$
--   where $p(\delta)=P\{|f|\le\delta\}$. With $H_f(\delta)=\delta\,p(\delta)$, they plug in $\delta=H_f^{-1}(R_n(\mathcal F))\wedge1$ to obtain $9R_n(\mathcal F)/\delta+(\log\log_2(2\delta^{-1})/n)^{1/2}$.
--
--   Precisely: let $p:\mathbb R\to\mathbb R$ satisfy $p\le1$, let $R>0$ and $n\in\mathbb N$, and set
--   $$
--   \delta^*=\sup\{\delta\in(0,1]:\ \delta\,p(\delta)\le R\}.
--   $$
--   Then $0<\delta^*\le1$, and for every $\eta>0$ there is $\delta\in(0,1]$ with
--   $$
--   p(\delta)+\frac8\delta R+\Big(\frac{\log\log_2(2/\delta)}{n}\Big)^{1/2}\ \le\ \frac{9R}{\delta^*}+\Big(\frac{\log\log_2(2/\delta^*)}{n}\Big)^{1/2}+\eta .
--   $$
--   Hence the infimum over $\delta\in(0,1]$ in Theorem 4 is at most $9R/\delta^*+(\log\log_2(2/\delta^*)/n)^{1/2}$.
--
--   **Formalization Note** The generalized inverse $H_f^{-1}(R)\wedge1$ is read as the supremum $\delta^*$ of the sublevel set $\{\delta\in(0,1]:H_f(\delta)\le R\}$. This set contains $\min(R,1)$ because $p\le1$. The supremum need not be attained, which is why the statement carries the slack $\eta$. No monotonicity or measurability of $p$ is needed.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 2, p. 9, paragraph after Theorem 4: with H_f(delta) = delta P{|f| <= delta}, plugging delta := H_f^{-1}(R_n(F)) min 1 into the second bound of Theorem 4 gives 9 R_n(F)/delta + (log log_2(2 delta^{-1})/n)^{1/2}

import Mathlib

namespace FoundationsML.MultiClass

theorem margin_inverse_scale_plugin_bound (p : ℝ → ℝ) (hp : ∀ δ, p δ ≤ 1) (R : ℝ) (hR : 0 < R) (n : ℕ) :
    0 < sSup {δ ∈ Set.Ioc (0 : ℝ) 1 | δ * p δ ≤ R} ∧
    sSup {δ ∈ Set.Ioc (0 : ℝ) 1 | δ * p δ ≤ R} ≤ 1 ∧
    ∀ η > 0, ∃ δ ∈ Set.Ioc (0 : ℝ) 1,
      p δ + (8 / δ * R + Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n)) ≤
        9 * R / sSup {δ ∈ Set.Ioc (0 : ℝ) 1 | δ * p δ ≤ R} +
          Real.sqrt (Real.log (Real.logb 2 (2 / sSup {δ ∈ Set.Ioc (0 : ℝ) 1 | δ * p δ ≤ R})) / n)
            + η := by sorry

end FoundationsML.MultiClass
