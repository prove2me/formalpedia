-- Prove2me | Theorems.hex_5d.hex_ba.Thm_FoundationsML_MultiClass_confidence_rated_adaboost_correlation_bound
-- name    : FoundationsML.MultiClass.confidence_rated_adaboost_correlation_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:08:07.336047+00:00
-- url     : https://prove2.me/theorems/5dbae585-3a8e-52ec-99e2-637688ae5eb3
-- title:
--   Confidence-rated AdaBoost: training error $\le\prod_t\sqrt{1-r_t^2}$ (Schapire–Singer Corollary 1)
-- statement:
--   This is Corollary 1 of Schapire and Singer, *Improved boosting algorithms using confidence-rated predictions*, Machine Learning 37(3):297–336, 1999, p. 6. It is equivalent to Theorem 6 of Freund and Schapire (1997). Chapter 9 of Mohri, Rostamizadeh and Talwalkar cites this paper for AdaBoost.MH.
--
--   **Setting (Figure 1 of the source).** There are $m\ge1$ training examples $(x_i,y_i)$ with $y_i\in\{-1,+1\}$. On rounds $t=1,\dots,T$ the weak hypotheses $h_t$ have range $[-1,+1]$, so the margins $u_t(i)=y_ih_t(x_i)$ lie in $[-1,+1]$. The distributions are $D_1(i)=1/m$ and
--   $$D_{t+1}(i)=\frac{D_t(i)e^{-\alpha_tu_t(i)}}{Z_t},\qquad Z_t=\sum_iD_t(i)e^{-\alpha_tu_t(i)}.$$
--   Let
--   $$r_t=\sum_iD_t(i)\,y_ih_t(x_i)=\mathbb E_{i\sim D_t}[y_ih_t(x_i)]$$
--   be the correlation of $h_t$ with the labels, and assume $|r_t|<1$.
--
--   **Statement.** If on every round
--   $$\alpha_t=\tfrac12\ln\frac{1+r_t}{1-r_t},$$
--   then the training error of $H=\operatorname{sign}\big(\sum_t\alpha_th_t\big)$ satisfies
--   $$\frac1m\Big|\Big\{i:\ \sum_{t=1}^T\alpha_tu_t(i)\le0\Big\}\Big|\le\prod_{t=1}^T\sqrt{1-r_t^2}.$$
--
--   So, with this setting of $\alpha_t$, the natural objective for the weak learner is to maximize $|r_t|$. For $\{-1,+1\}$-valued hypotheses, $r_t=1-2\epsilon_t$ and the bound becomes the familiar $\prod_t2\sqrt{\epsilon_t(1-\epsilon_t)}$.
--
--   **Formalization Note.** As in the formalization of Theorem 1, the margins $u_t(i)$ are given directly, and the recursions are hypotheses for $t\ge1$.
-- source:
--   Schapire, Singer, Improved boosting algorithms using confidence-rated predictions, Machine Learning 37(3):297-336, 1999 (https://link.springer.com/article/10.1023/A:1007614523901), p. 6, Corollary 1 (= Freund & Schapire 1997, Theorem 6). Cited in Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., Section 9.6 (AdaBoost.MH)

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem confidence_rated_adaboost_correlation_bound (m T : ℕ) (hm : 0 < m) (u : ℕ → Fin m → ℝ) (α : ℕ → ℝ)
    (D : ℕ → Fin m → ℝ) (Z r : ℕ → ℝ)
    (hD1 : ∀ i, D 1 i = 1 / m)
    (hZ : ∀ t, 1 ≤ t → Z t = ∑ i, D t i * Real.exp (-(α t * u t i)))
    (hD : ∀ t, 1 ≤ t → ∀ i, D (t + 1) i = D t i * Real.exp (-(α t * u t i)) / Z t)
    (hu : ∀ t, 1 ≤ t → ∀ i, u t i ∈ Set.Icc (-1 : ℝ) 1)
    (hr : ∀ t, 1 ≤ t → r t = ∑ i, D t i * u t i) (hr1 : ∀ t, 1 ≤ t → |r t| < 1)
    (hα : ∀ t, 1 ≤ t → α t = 1 / 2 * Real.log ((1 + r t) / (1 - r t))) :
    ((univ.filter (fun i : Fin m => ∑ t ∈ Icc 1 T, α t * u t i ≤ 0)).card : ℝ) / m ≤
      ∏ t ∈ Icc 1 T, Real.sqrt (1 - r t ^ 2) := by sorry

end FoundationsML.MultiClass
