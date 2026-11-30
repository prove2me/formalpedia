-- Prove2me | Theorems.hex_5e.hex_02.Thm_FoundationsML_MultiClass_confidence_rated_adaboost_training_error_bound
-- name    : FoundationsML.MultiClass.confidence_rated_adaboost_training_error_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:00:42.189931+00:00
-- url     : https://prove2.me/theorems/5e0232e2-4e2c-5808-b3ec-c9884f2634d8
-- title:
--   Confidence-rated AdaBoost: training error $\le\prod_t Z_t$ (Schapire–Singer Theorem 1)
-- statement:
--   This is Theorem 1 of Schapire and Singer, *Improved boosting algorithms using confidence-rated predictions*, Machine Learning 37(3):297–336, 1999, p. 4. Chapter 9 of Mohri, Rostamizadeh and Talwalkar cites this paper for AdaBoost.MH, which it derives as a special instance of AdaBoost. The theorem is the training-error bound of AdaBoost with *real-valued* (confidence-rated) weak hypotheses.
--
--   **Setting (Figure 1 of the source).** There are $m\ge1$ training examples $(x_i,y_i)$ with $y_i\in\{-1,+1\}$. On rounds $t=1,\dots,T$ the algorithm chooses a weak hypothesis $h_t:X\to\mathbb R$ and a weight $\alpha_t\in\mathbb R$. Write $u_t(i)=y_ih_t(x_i)$. The distributions are $D_1(i)=1/m$ and
--   $$D_{t+1}(i)=\frac{D_t(i)\,e^{-\alpha_tu_t(i)}}{Z_t},\qquad Z_t=\sum_iD_t(i)\,e^{-\alpha_tu_t(i)}.$$
--   The final hypothesis is $H(x)=\operatorname{sign}(f(x))$ with $f(x)=\sum_{t=1}^T\alpha_th_t(x)$.
--
--   **Statement.** The fraction of training examples on which $y_if(x_i)\le0$, in particular those misclassified by $H$, satisfies
--   $$\frac1m\Big|\Big\{i:\ \sum_{t=1}^T\alpha_tu_t(i)\le0\Big\}\Big|\le\prod_{t=1}^TZ_t.$$
--
--   This bound is the starting point of the paper: it motivates choosing $\alpha_t$ and $h_t$ on each round to minimize $Z_t$.
--
--   **Formalization Note.** Only the margins $u_t(i)=y_ih_t(x_i)$ enter, so they are given directly. The recursion for $D$ and the definition of $Z_t$ are hypotheses for $t\ge1$. An example with $f(x_i)=0$ is counted as an error.
-- source:
--   Schapire, Singer, Improved boosting algorithms using confidence-rated predictions, Machine Learning 37(3):297-336, 1999 (https://link.springer.com/article/10.1023/A:1007614523901), p. 4, Figure 1 and Theorem 1. Cited in Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., Section 9.6 (AdaBoost.MH)

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem confidence_rated_adaboost_training_error_bound (m T : ℕ) (hm : 0 < m) (u : ℕ → Fin m → ℝ) (α : ℕ → ℝ)
    (D : ℕ → Fin m → ℝ) (Z : ℕ → ℝ)
    (hD1 : ∀ i, D 1 i = 1 / m)
    (hZ : ∀ t, 1 ≤ t → Z t = ∑ i, D t i * Real.exp (-(α t * u t i)))
    (hD : ∀ t, 1 ≤ t → ∀ i, D (t + 1) i = D t i * Real.exp (-(α t * u t i)) / Z t) :
    ((univ.filter (fun i : Fin m => ∑ t ∈ Icc 1 T, α t * u t i ≤ 0)).card : ℝ) / m ≤
      ∏ t ∈ Icc 1 T, Z t := by sorry

end FoundationsML.MultiClass
