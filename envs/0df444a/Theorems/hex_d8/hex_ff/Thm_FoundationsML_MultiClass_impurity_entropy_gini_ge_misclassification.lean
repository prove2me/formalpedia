-- Prove2me | Theorems.hex_d8.hex_ff.Thm_FoundationsML_MultiClass_impurity_entropy_gini_ge_misclassification
-- name    : FoundationsML.MultiClass.impurity_entropy_gini_ge_misclassification
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:05:25.649997+00:00
-- url     : https://prove2.me/theorems/d8ff2042-859a-4bcf-8ace-ce34cc7c1aba
-- title:
--   Entropy and Gini impurities upper-bound the misclassification impurity
-- statement:
--   This formalizes the statement of Section 9.3.3 that the entropy and Gini index impurity functions are upper bounds on the misclassification impurity function.
--
--   Let $k\ge1$ and let $p=(p_1,\dots,p_k)$ be a probability vector, i.e. $p_l\ge0$ and $\sum_{l=1}^k p_l=1$; in the decision-tree setting $p_l=p_l(n)$ is the fraction of the points at a node $n$ that belong to class $l$. The three node impurities are
--
--   $$
--   F_{\rm mis}(p)=1-\max_{l\in[k]}p_l,\qquad F_{\rm ent}(p)=-\sum_{l=1}^k p_l\log_2 p_l,\qquad F_{\rm Gini}(p)=\sum_{l=1}^k p_l(1-p_l).
--   $$
--
--   Then
--
--   $$
--   F_{\rm mis}(p)\le F_{\rm Gini}(p)\qquad\text{and}\qquad F_{\rm mis}(p)\le F_{\rm ent}(p).
--   $$
--
--   These comparisons justify using the smooth entropy and Gini criteria in place of the piecewise-linear misclassification criterion when growing decision trees.
--
--   **Formalization Note** The maximum is `Finset.sup'` over `Fin k`, and $\log_2$ is `Real.logb 2` with the convention $0\log_2 0=0$ (Lean's `Real.log 0 = 0`).
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Section 9.3.3 (Decision trees), definitions of the misclassification, entropy and Gini impurities, p. 226

import Mathlib

namespace FoundationsML.MultiClass

theorem impurity_entropy_gini_ge_misclassification {k : ℕ} (hk : 0 < k) (p : Fin k → ℝ) (hp0 : ∀ l, 0 ≤ p l) (hp1 : ∑ l, p l = 1) :
    1 - Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩) p ≤ ∑ l, p l * (1 - p l) ∧
    1 - Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩) p ≤
      -∑ l, p l * Real.logb 2 (p l) := by sorry

end FoundationsML.MultiClass
