-- Prove2me | Theorems.hex_54.hex_a7.Thm_FoundationsML_MultiClass_decision_tree_gini_boosting
-- name    : FoundationsML.MultiClass.decision_tree_gini_boosting
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:08:08.91461+00:00
-- url     : https://prove2.me/theorems/54a7e304-6b49-57d7-ba73-e44a026c3c10
-- title:
--   Kearns–Mansour Theorem 8: top-down Gini trees boost, $t\ge2^{93/(\gamma^2\varepsilon^2)}$ splits suffice
-- statement:
--   This is Theorem 8 of Kearns and Mansour, *On the boosting ability of top-down decision tree learning algorithms* (STOC 1996; JCSS 1999), p. 11: the boosting guarantee for top-down decision-tree learning with the Gini criterion $G(q)=4q(1-q)$. The chapter notes of Chapter 9 of Mohri, Rostamizadeh and Talwalkar (p. 236) cite it. It is stated here for an abstract run of the algorithm.
--
--   **Setting.** For each $t\ge1$, the tree $T_t$ has at most $t$ leaves. Leaf $\ell$ is reached with probability $w_t(\ell)\ge0$, where $\sum_\ell w_t(\ell)=1$, and has positive-label probability $q_t(\ell)\in[0,1]$. Its training error and Gini potential are
--   $$\epsilon_t=\sum_\ell w_t(\ell)\min\{q_t(\ell),1-q_t(\ell)\},\qquad G_t=\sum_\ell w_t(\ell)\,4q_t(\ell)(1-q_t(\ell)).$$
--   The greedy step is assumed to satisfy, for every leaf $\ell$ of $T_t$,
--   $$G_{t+1}\le G_t-w_t(\ell)\cdot16\gamma^2\big(q_t(\ell)(1-q_t(\ell))\big)^2.$$
--   This is what TopDown guarantees under the Weak Hypothesis Assumption with advantage $0<\gamma\le1$. Splitting any leaf $\ell$ with its balanced-distribution witness reduces the potential by at least that amount (Lemmas 2 and 5 of the paper, scaled by $w_t(\ell)$), and the greedy choice is at least as good.
--
--   **Statement.** For every $\varepsilon\in(0,1]$ and every $t\ge1$,
--   $$t\ge2^{93/(\gamma^2\varepsilon^2)}\quad\Longrightarrow\quad\epsilon_t\le G_t\le\varepsilon.$$
--
--   This is the paper's bound $t\ge2^{c/(\gamma^2\epsilon^2)}$ (Eq. (36)) with the explicit constant $c=93$.
--
--   **Formalization Note.** The tree after round $t$ is represented only by its leaf distribution $(w_t,q_t)$ on `Fin (n t)` with $n_t\le t$. The greedy step is the hypothesis `hstep`. Lemma 2 (`decision_tree_weak_split_nondegenerate`) and Lemma 5 (`decision_tree_gini_split_drop`) justify that hypothesis and are formalized separately.
-- source:
--   Kearns, Mansour, On the boosting ability of top-down decision tree learning algorithms, STOC 1996 / JCSS 58 (1999); draft https://www.cis.upenn.edu/~mkearns/papers/topdown.pdf, pp. 11-12, Theorem 8 (Eq. (36)) and its proof. Cited in Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., Section 9.6, p. 236

import Mathlib

namespace FoundationsML.MultiClass

theorem decision_tree_gini_boosting (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ t → n t ≤ t)
    (w q : (t : ℕ) → Fin (n t) → ℝ) (hw0 : ∀ t l, 0 ≤ w t l) (hw1 : ∀ t, ∑ l, w t l = 1)
    (hq0 : ∀ t l, 0 ≤ q t l) (hq1 : ∀ t l, q t l ≤ 1)
    (hstep : ∀ t, 1 ≤ t → ∀ l : Fin (n t),
      ∑ l', w (t + 1) l' * (4 * q (t + 1) l' * (1 - q (t + 1) l')) ≤
        ∑ l', w t l' * (4 * q t l' * (1 - q t l')) -
          w t l * (16 * γ ^ 2 * (q t l * (1 - q t l)) ^ 2)) :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ t : ℕ, 1 ≤ t → (2 : ℝ) ^ (93 / (γ ^ 2 * ε ^ 2)) ≤ (t : ℝ) →
      ∑ l, w t l * min (q t l) (1 - q t l) ≤ ∑ l, w t l * (4 * q t l * (1 - q t l)) ∧
        ∑ l, w t l * (4 * q t l * (1 - q t l)) ≤ ε := by sorry

end FoundationsML.MultiClass
