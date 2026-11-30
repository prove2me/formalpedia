-- Prove2me | Theorems.hex_65.hex_34.Thm_FoundationsML_MultiClass_decision_tree_gini_criterion_recurrence
-- name    : FoundationsML.MultiClass.decision_tree_gini_criterion_recurrence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:45:55.747816+00:00
-- url     : https://prove2.me/theorems/6534d660-74c0-50ff-93f1-39428c9618e5
-- title:
--   Kearns–Mansour Theorem 8: solving the Gini recurrence, $t\ge2^{93/(\gamma^2\varepsilon^2)}$ suffices
-- statement:
--   This is the final step of the proof of Theorem 8 of Kearns and Mansour, *On the boosting ability of top-down decision tree learning algorithms* (STOC 1996; JCSS 1999), p. 12, for the Gini criterion $G(q)=4q(1-q)$. The paper says: "From this it is not difficult to verify that $t\ge2^{c/(\gamma^2\epsilon^2)}$, for some constant $c$, suffices to obtain $\epsilon_t\le G_t\le\epsilon$." Here the constant is made explicit, $c=93$. The chapter notes of Chapter 9 of Mohri, Rostamizadeh and Talwalkar cite this result.
--
--   **Setting.** Let $G_t\ge0$ be the Gini potential of the tree after $t$ splits, with $G_1\le1$, and let $0<\gamma\le1$ be the advantage. Assume the recurrence inequality (40) of the paper:
--   $$G_{t+1}\le G_t-\frac{\gamma^2G_t^3}{128\,t}\qquad(t\ge1).$$
--
--   **Statement.** For every $\varepsilon\in(0,1]$ and every $t\ge1$,
--   $$t\ge2^{93/(\gamma^2\varepsilon^2)}\quad\Longrightarrow\quad G_t\le\varepsilon.$$
--
--   Since the training error satisfies $\epsilon_t\le G_t$, this is the Gini tree-size bound of Theorem 8 with an explicit constant.
--
--   **Formalization Note.** $(G_t)$ is an arbitrary nonnegative real sequence indexed by $\mathbb N$; only indices $t\ge1$ are used. The power $2^{93/(\gamma^2\varepsilon^2)}$ is `Real.rpow`.
-- source:
--   Kearns, Mansour, On the boosting ability of top-down decision tree learning algorithms, STOC 1996 / JCSS 58 (1999); draft https://www.cis.upenn.edu/~mkearns/papers/topdown.pdf, pp. 11-12, Theorem 8, recurrence (40) and the concluding sentence of its proof. Cited in Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., Section 9.6, p. 236

import Mathlib

namespace FoundationsML.MultiClass

theorem decision_tree_gini_criterion_recurrence (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (G : ℕ → ℝ)
    (hG0 : ∀ t, 0 ≤ G t) (hG1 : G 1 ≤ 1)
    (hrec : ∀ t : ℕ, 1 ≤ t → G (t + 1) ≤ G t - γ ^ 2 * G t ^ 3 / (128 * t)) :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ t : ℕ, 1 ≤ t → (2 : ℝ) ^ (93 / (γ ^ 2 * ε ^ 2)) ≤ (t : ℝ) →
      G t ≤ ε := by sorry

end FoundationsML.MultiClass
