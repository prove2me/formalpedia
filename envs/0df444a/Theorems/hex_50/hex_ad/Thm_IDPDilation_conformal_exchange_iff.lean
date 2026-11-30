-- Prove2me | Theorems.hex_50.hex_ad.Thm_IDPDilation_conformal_exchange_iff
-- name    : IDPDilation.conformal_exchange_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:42:51.006547+00:00
-- url     : https://prove2.me/theorems/50ad5d7e-3201-5511-8d27-98c83da065e6
-- title:
--   A solution exchange $(x_1+y,\,x_2-y)$ preserves all separable convex objectives iff $y\sqsubseteq x_2-x_1$
-- statement:
--   Let $x_1,x_2,y\in\mathbb R^n$ and consider the partial solution exchange $\hat x_1=x_1+y$, $\hat x_2=x_2-y$. Then the exchange does not increase the objective value of any separable convex function, i.e.
--
--   $$\sum_{j}\big(f_j(x_{1,j}+y_j)+f_j(x_{2,j}-y_j)\big)\le\sum_{j}\big(f_j(x_{1,j})+f_j(x_{2,j})\big)$$
--
--   for all convex $f_1,\dots,f_n:\mathbb R\to\mathbb R$, if and only if $y$ is conformal to $x_2-x_1$, written $y\sqsubseteq x_2-x_1$:
--
--   $$y_j\,(x_{2,j}-x_{1,j})\ge0\quad\text{and}\quad|y_j|\le|x_{2,j}-x_{1,j}|\qquad\text{for all }j.$$
--
--   In the language of Ligthart, Section 2, this says $[\hat x_1,\hat x_2]\prec_r[x_1,x_2]$ (row-wise majorization) if and only if $y\sqsubseteq x_2-x_1$. This is the basic exchange principle behind all pairwise solution modifications in the proof of periodic convexity.
--
--   **Formalization Note** The convex functions are real-valued convex functions on $\mathbb R$ (`ConvexOn ℝ Set.univ`).
-- source:
--   K. Ligthart, Integer decomposition property and dilations (cited as [Lig26] in Koutecký–Lassota–Ligthart, 4-Block IP is in FPT), Section 2, p. 6: 'Let x1, x2 in R^n and let y in R^n describe a partial solution exchange x̂1 = x1 + y, x̂2 = x2 − y. Such modification y preserves the objective value, i.e., [x̂1, x̂2] ≺_r [x1, x2], if and only if the modification vector y is conformal to the difference x2 − x1 [39].' [39]: Marshall, Olkin, Arnold, Inequalities: Theory of Majorization and Its Applications.

import Mathlib

namespace IDPDilation

theorem conformal_exchange_iff {n : ℕ} (x₁ x₂ y : Fin n → ℝ) :
    (∀ f : Fin n → ℝ → ℝ, (∀ j, ConvexOn ℝ Set.univ (f j)) →
      ∑ j, (f j (x₁ j + y j) + f j (x₂ j - y j)) ≤ ∑ j, (f j (x₁ j) + f j (x₂ j))) ↔
    ∀ j, 0 ≤ y j * (x₂ j - x₁ j) ∧ |y j| ≤ |x₂ j - x₁ j| := by
  sorry

end IDPDilation
