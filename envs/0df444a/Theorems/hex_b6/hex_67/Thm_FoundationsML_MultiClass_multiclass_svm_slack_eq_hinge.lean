-- Prove2me | Theorems.hex_b6.hex_67.Thm_FoundationsML_MultiClass_multiclass_svm_slack_eq_hinge
-- name    : FoundationsML.MultiClass.multiclass_svm_slack_eq_hinge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:40:24.893055+00:00
-- url     : https://prove2.me/theorems/b66793b5-dd8c-4a88-b704-e8119874110a
-- title:
--   Multi-class SVM: optimal slack equals the multi-class hinge loss and bounds the 0-1 loss
-- statement:
--   This relates the slack variables of the multi-class SVM primal problem (Section 9.3.1) to the multi-class hinge loss $\xi_i$ appearing in (9.12).
--
--   Let $\mathcal Y$ be a finite label set with $|\mathcal Y|\ge2$, $\Phi:\mathcal X\to\mathbb H$ a feature map into a real inner product space, $W=(w_l)_{l\in\mathcal Y}$ a family of weight vectors, and $(x_i,y_i)$ a labeled example. Define the multi-class hinge loss
--   $$
--   \xi_i^\star=\max\Big(1-\big[w_{y_i}\cdot\Phi(x_i)-\max_{l\ne y_i}w_l\cdot\Phi(x_i)\big],\,0\Big).
--   $$
--   Then:
--
--   1. a real number $t$ satisfies the primal constraints for example $i$, namely $t\ge0$ and $w_{y_i}\cdot\Phi(x_i)\ge w_l\cdot\Phi(x_i)+1-t$ for all $l\ne y_i$, if and only if $t\ge\xi_i^\star$;
--   2. $\xi_i^\star$ upper-bounds the zero-one loss of the decision function $x\mapsto\operatorname{argmax}_lw_l\cdot\Phi(x)$, with ties counted as errors: if some $l\ne y_i$ has $w_l\cdot\Phi(x_i)\ge w_{y_i}\cdot\Phi(x_i)$, then $\xi_i^\star\ge1$.
--
--   By item 1, for fixed $W$ and $C\ge0$, minimizing the primal objective over $\xi$ gives exactly $\xi_i=\xi^\star_i$. The multi-class SVM therefore minimizes $\frac12\sum_l\|w_l\|^2+C\sum_i\xi_i^\star$, which is the right-hand side of (9.12) up to the regularization trade-off. Item 2 shows that $\frac1m\sum_i\xi^\star_i$ dominates the empirical error.
--
--   **Formalization Note** The maximum over $l\ne y_i$ is `Finset.sup'` over `Finset.univ.erase yi`, which is nonempty because $|\mathcal Y|\ge2$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Section 9.3.1, definition of ξ_i after (9.12) and the primal problem, p. 221

import Mathlib

namespace FoundationsML.MultiClass

theorem multiclass_svm_slack_eq_hinge {X E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype Y] [DecidableEq Y] [Nontrivial Y]
    (Φ : X → E) (W : Y → E) (x : X) (yi : Y) :
    (∀ t : ℝ, (0 ≤ t ∧ ∀ l, l ≠ yi → inner ℝ (W l) (Φ x) + 1 - t ≤ inner ℝ (W yi) (Φ x)) ↔
      max 0 (1 - (inner ℝ (W yi) (Φ x) - (Finset.univ.erase yi).sup'
        Finset.univ_nontrivial.erase_nonempty (fun l => inner ℝ (W l) (Φ x)))) ≤ t) ∧
    ((if ∃ l, l ≠ yi ∧ inner ℝ (W yi) (Φ x) ≤ inner ℝ (W l) (Φ x) then (1 : ℝ) else 0) ≤
      max 0 (1 - (inner ℝ (W yi) (Φ x) - (Finset.univ.erase yi).sup'
        Finset.univ_nontrivial.erase_nonempty (fun l => inner ℝ (W l) (Φ x))))) := by sorry

end FoundationsML.MultiClass
