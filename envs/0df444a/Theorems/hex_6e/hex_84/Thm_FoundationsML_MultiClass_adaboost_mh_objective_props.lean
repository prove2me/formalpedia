-- Prove2me | Theorems.hex_6e.hex_84.Thm_FoundationsML_MultiClass_adaboost_mh_objective_props
-- name    : FoundationsML.MultiClass.adaboost_mh_objective_props
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:55:26.252226+00:00
-- url     : https://prove2.me/theorems/6e84ea28-bfca-4c17-8923-dd42d6d8201c
-- title:
--   AdaBoost.MH objective: convex, differentiable upper bound on the multi-label loss (9.14), corrected
-- statement:
--   This is the corrected statement of the properties of the AdaBoost.MH objective (Section 9.3.2): it is convex, differentiable, and an upper bound on the multi-label training loss of $\operatorname{sgn}(f_N)$.
--
--   Let $\mathcal Y=\{-1,+1\}^k$, let $S=((x_1,y_1),\dots,(x_m,y_m))$ be a multi-label sample with $y_i[l]\in\{-1,+1\}$, let $h_1,\dots,h_N:\mathcal X\times[k]\to\mathbb R$ be base classifiers, and for $\bar\alpha\in\mathbb R^N$ put $f_N=\sum_{j=1}^N\bar\alpha_jh_j$. The objective (9.13) is
--   $$
--   F(\bar\alpha)=\sum_{i=1}^m\sum_{l=1}^k e^{-y_i[l]\,f_N(x_i,l)}.
--   $$
--   Then:
--
--   1. $F$ is convex on $\mathbb R^N$;
--   2. $F$ is differentiable at every point;
--   3. for every $\bar\alpha$,
--   $$
--   \sum_{i=1}^m\sum_{l=1}^k1_{y_i[l]\,f_N(x_i,l)\le0}\le F(\bar\alpha).
--   $$
--
--   The left side of item 3 counts, up to ties at $0$, the label coordinates misclassified by $\operatorname{sgn}(f_N)$. The book's (9.14) writes the indicator as $1_{y_i[l]\ne f_N(x_i,l)}$, which compares a label with a real-valued score. In that form the inequality is false; see `adaboost_mh_loss_bound_printed`. These properties justify running coordinate descent on $F$, which is AdaBoost.MH.
--
--   **Formalization Note** Labels $\pm1$ are encoded as `Bool` via `if y i l then 1 else -1`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Section 9.3.2 (AdaBoost.MH), objective (9.13) and inequality (9.14), p. 222

import Mathlib

namespace FoundationsML.MultiClass

theorem adaboost_mh_objective_props {X : Type*} (k m N : ℕ) (S : Fin m → X)
    (y : Fin m → Fin k → Bool) (h : Fin N → X × Fin k → ℝ) :
    ConvexOn ℝ Set.univ (fun α : Fin N → ℝ => ∑ i, ∑ l,
      Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l)))) ∧
    Differentiable ℝ (fun α : Fin N → ℝ => ∑ i, ∑ l,
      Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l)))) ∧
    ∀ α : Fin N → ℝ, (∑ i, ∑ l,
      (if (if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l) ≤ 0 then (1 : ℝ) else 0)) ≤
      ∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) := by sorry

end FoundationsML.MultiClass
