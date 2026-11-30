-- Prove2me | Theorems.hex_97.hex_c5.Thm_FoundationsML_MultiClass_adaboost_mr_objective_convex_differentiable
-- name    : FoundationsML.MultiClass.adaboost_mr_objective_convex_differentiable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:21:08.372607+00:00
-- url     : https://prove2.me/theorems/97c5495c-5634-4bc1-8a12-31bc1e8e06ad
-- title:
--   AdaBoost.MR objective is convex and differentiable (Exercise 9.4(a))
-- statement:
--   This is Exercise 9.4(a): the AdaBoost.MR objective is convex and differentiable.
--
--   Let $\mathcal Y=\{1,\dots,k\}$, let $S=((x_1,y_1),\dots,(x_m,y_m))\in(\mathcal X\times\mathcal Y)^m$, and let $h_1,\dots,h_N:\mathcal X\times\mathcal Y\to\mathbb R$ be base hypotheses. The objective (9.26) is the function of $\bar\alpha\in\mathbb R^N$
--   $$
--   F(\bar\alpha)=\sum_{i=1}^m\sum_{l\ne y_i}\exp\Bigl(-\sum_{j=1}^N\bar\alpha_j\bigl(h_j(x_i,y_i)-h_j(x_i,l)\bigr)\Bigr).
--   $$
--   Then $F$ is convex on $\mathbb R^N$ and differentiable at every point.
--
--   Convexity and differentiability of $F$ justify minimizing it by coordinate descent, which yields the AdaBoost.MR algorithm (Exercise 9.4(c)).
--
--   **Formalization Note** $\bar\alpha$ ranges over `Fin N → ℝ`, and the inner sum runs over `Finset.univ.erase yᵢ`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Exercise 9.4(a), p. 238, objective (9.26)

import Mathlib

namespace FoundationsML.MultiClass

theorem adaboost_mr_objective_convex_differentiable {X : Type*} (k m N : ℕ)
    (S : Fin m → X × Fin k) (h : Fin N → X × Fin k → ℝ) :
    ConvexOn ℝ Set.univ (fun α : Fin N → ℝ => ∑ i, ∑ l ∈ Finset.univ.erase (S i).2,
      Real.exp (-((∑ j, α j * h j ((S i).1, (S i).2)) - ∑ j, α j * h j ((S i).1, l)))) ∧
    Differentiable ℝ (fun α : Fin N → ℝ => ∑ i, ∑ l ∈ Finset.univ.erase (S i).2,
      Real.exp (-((∑ j, α j * h j ((S i).1, (S i).2)) - ∑ j, α j * h j ((S i).1, l)))) := by sorry

end FoundationsML.MultiClass
