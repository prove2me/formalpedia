-- Prove2me | Theorems.hex_9c.hex_2d.Thm_FoundationsML_MultiClass_adaboost_mr_error_le_objective
-- name    : FoundationsML.MultiClass.adaboost_mr_error_le_objective
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:19:57.785056+00:00
-- url     : https://prove2.me/theorems/9c2d1316-fdd5-47d0-bd3f-9cd23c3181cd
-- title:
--   Multi-class training error ≤ AdaBoost.MR objective / m (Exercise 9.4(b), corrected)
-- statement:
--   This is the corrected form of Exercise 9.4(b): the empirical multi-class error of a combined hypothesis is bounded by the normalized AdaBoost.MR objective.
--
--   Let $\mathcal Y=\{1,\dots,k\}$ with $k\ge2$, let $S=((x_1,y_1),\dots,(x_m,y_m))\in(\mathcal X\times\mathcal Y)^m$ with $m\ge1$, let $h_1,\dots,h_N:\mathcal X\times\mathcal Y\to\mathbb R$ be base hypotheses, and let $\bar\alpha\in\mathbb R^N$. Put $f_N=\sum_{j=1}^N\bar\alpha_jh_j$, let $\rho_{f_N}(x,y)=f_N(x,y)-\max_{y'\ne y}f_N(x,y')$ be its multi-class margin, and let
--   $$
--   F(\bar\alpha)=\sum_{i=1}^m\sum_{l\ne y_i}e^{-(f_N(x_i,y_i)-f_N(x_i,l))}
--   $$
--   be the AdaBoost.MR objective (9.26). Then
--   $$
--   \frac1m\sum_{i=1}^m1_{\rho_{f_N}(x_i,y_i)\le0}\le\frac1m\,F(\bar\alpha).
--   $$
--
--   The exercise prints the right-hand side as $\frac1{k-1}F(\bar\alpha)$, and the companion theorem `adaboost_mr_error_le_objective_printed` shows that version is false. The normalization $\frac1m$ is the correct one. Up to the factor $k-1$, it is the objective under the initial AdaBoost.MR distribution $1/(m(k-1))$ on pairs $(i,l)$. This bound turns the objective into an upper bound on the training error, the first step of part (d).
--
--   **Formalization Note** The margin is `MarginFunction`, whose maximum runs over exactly the labels $y'\ne y_i$. No $\pm1$ restriction on the $h_j$ is needed.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Exercise 9.4(b), p. 238, objective (9.26)

import Mathlib
import Definitions.hex_5b.hex_e5.Def_FoundationsML_MultiClass_MarginFunction_v2

namespace FoundationsML.MultiClass

theorem adaboost_mr_error_le_objective {X : Type*} (k m N : ℕ) (hk : 2 ≤ k) (hm : 0 < m)
    (S : Fin m → X × Fin k) (h : Fin N → X × Fin k → ℝ) (α : Fin N → ℝ) :
    (1 / (m : ℝ)) * ∑ i, (if MarginFunction (fun z => ∑ j, α j * h j z) (S i).1 (S i).2 ≤ 0
      then (1 : ℝ) else 0) ≤
    (1 / (m : ℝ)) * ∑ i, ∑ l ∈ Finset.univ.erase (S i).2,
      Real.exp (-((∑ j, α j * h j ((S i).1, (S i).2)) - ∑ j, α j * h j ((S i).1, l))) := by sorry

end FoundationsML.MultiClass
