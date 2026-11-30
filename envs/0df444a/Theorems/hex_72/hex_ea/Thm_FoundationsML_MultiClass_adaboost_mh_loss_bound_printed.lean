-- Prove2me | Theorems.hex_72.hex_ea.Thm_FoundationsML_MultiClass_adaboost_mh_loss_bound_printed
-- name    : FoundationsML.MultiClass.adaboost_mh_loss_bound_printed
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:55:23.101586+00:00
-- url     : https://prove2.me/theorems/72ea3737-8e9f-51e6-bafe-1752fd9e99ed
-- title:
--   Inequality (9.14) as printed (false)
-- statement:
--   This is inequality (9.14) of Section 9.3.2 exactly as printed. **It is false**, and it is published so that its disproof can be recorded.
--
--   Let $S=((x_1,y_1),\dots,(x_m,y_m))$ be a multi-label sample with $y_i[l]\in\{-1,+1\}$, let $h_1,\dots,h_N:\mathcal X\times[k]\to\{-1,+1\}$ be base classifiers, $\bar\alpha\in\mathbb R^N$, and $f_N=\sum_j\bar\alpha_jh_j$. The book asserts
--   $$
--   \sum_{i=1}^m\sum_{l=1}^k1_{y_i[l]\ne f_N(x_i,l)}\le\sum_{i=1}^m\sum_{l=1}^k e^{-y_i[l]f_N(x_i,l)} .
--   $$
--
--   Since $f_N$ is real-valued, $y_i[l]\ne f_N(x_i,l)$ holds whenever the score is not exactly $\pm1$, even if its sign is correct. A counterexample has $m=k=N=1$, $h_1\equiv1$, $\bar\alpha_1=\frac12$ and $y_1[1]=+1$: the left side is $1$ and the right side is $e^{-1/2}<1$. The intended inequality, with the indicator $1_{y_i[l]f_N(x_i,l)\le0}$, is `adaboost_mh_objective_props`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Section 9.3.2 (AdaBoost.MH), objective (9.13) and inequality (9.14), p. 222

import Mathlib

namespace FoundationsML.MultiClass

theorem adaboost_mh_loss_bound_printed {X : Type} (k m N : ℕ) (S : Fin m → X)
    (y : Fin m → Fin k → Bool) (h : Fin N → X × Fin k → ℝ)
    (hpm : ∀ j z, h j z = 1 ∨ h j z = -1) (α : Fin N → ℝ) :
    (∑ i, ∑ l,
      (if (if y i l then (1 : ℝ) else -1) ≠ ∑ j, α j * h j (S i, l) then (1 : ℝ) else 0)) ≤
      ∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) := by sorry

end FoundationsML.MultiClass
