-- Prove2me | Theorems.hex_89.hex_d8.Thm_FoundationsML_MultiClass_decision_tree_sqrt_criterion_recurrence
-- name    : FoundationsML.MultiClass.decision_tree_sqrt_criterion_recurrence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:42:09.4915+00:00
-- url     : https://prove2.me/theorems/89d8cce8-f72a-570e-b3ff-972bb48c33b1
-- title:
--   Kearns–Mansour Theorem 10: solving the potential recurrence for $G(q)=2\sqrt{q(1-q)}$
-- statement:
--   This is the recurrence argument in the proof of Theorem 10 of Kearns and Mansour, *On the boosting ability of top-down decision tree learning algorithms* (STOC 1996; JCSS 1999), p. 12, for the splitting criterion $G(q)=2\sqrt{q(1-q)}$. The chapter notes of Chapter 9 of Mohri, Rostamizadeh and Talwalkar cite this result.
--
--   **Setting.** Let $G_t\ge0$ be the potential of the tree after $t$ splits, with $G_1\le1$, and let $0<\gamma\le1$ be the advantage. The proof of Theorem 10 shows (Eq. (46)) that at every round $t\ge1$ some leaf, with positive-label probability $q\in[0,1]$, can be split so that the potential drops by at least
--   $$\frac{\gamma^2(1-2q)^2G_t}{4t}+\frac{\gamma^2q(1-q)G_t}{t}.$$
--   That is,
--   $$G_{t+1}\le G_t-\frac{\gamma^2(1-2q)^2G_t}{4t}-\frac{\gamma^2q(1-q)G_t}{t}.$$
--
--   **Statement.** Under this hypothesis, for all $t\ge1$:
--   1. $G_{t+1}\le\big(1-\frac{\gamma^2}{4t}\big)G_t$;
--   2. $G_t\le t^{-\gamma^2/4}$;
--   3. for every $\varepsilon\in(0,1]$, if $t\ge(1/\varepsilon)^{4/\gamma^2}$ then $G_t\le\varepsilon$;
--   4. in particular, the paper's threshold $t\ge(1/\varepsilon)^{32/\gamma^2}$ (Eq. (45)) suffices.
--
--   Since the training error satisfies $\epsilon_t\le G_t$, this gives the tree-size bound of Theorem 10.
--
--   The paper splits into the cases $q\in[1/4,3/4]$ and $q\notin[1/4,3/4]$ to obtain the weaker recurrence $G_{t+1}\le(1-\gamma^2/(16t))G_t$ (Eq. (47)). In fact the two terms of the drop always add up to exactly $\gamma^2G_t/(4t)$, because
--   $$\tfrac14(1-2q)^2+q(1-q)=\tfrac14.$$
--   This improves the exponent from $32/\gamma^2$ to $4/\gamma^2$.
--
--   **Formalization Note.** $(G_t)$ is an arbitrary nonnegative real sequence indexed by $\mathbb N$; only indices $t\ge1$ are used. Powers with real exponents are `Real.rpow`.
-- source:
--   Kearns, Mansour, On the boosting ability of top-down decision tree learning algorithms, STOC 1996 / JCSS 58 (1999); draft https://www.cis.upenn.edu/~mkearns/papers/topdown.pdf, p. 12, Theorem 10 and its proof (Eqs. (45)-(47)). Cited in Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., Section 9.6, p. 236

import Mathlib

namespace FoundationsML.MultiClass

theorem decision_tree_sqrt_criterion_recurrence (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (G : ℕ → ℝ)
    (hG0 : ∀ t, 0 ≤ G t) (hG1 : G 1 ≤ 1)
    (hrec : ∀ t : ℕ, 1 ≤ t → ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧
      G (t + 1) ≤ G t - (γ ^ 2 * (1 - 2 * q) ^ 2 * G t / (4 * t) + γ ^ 2 * (q * (1 - q)) * G t / t)) :
    (∀ t : ℕ, 1 ≤ t → G (t + 1) ≤ (1 - γ ^ 2 / (4 * t)) * G t) ∧
    (∀ t : ℕ, 1 ≤ t → G t ≤ (t : ℝ) ^ (-(γ ^ 2 / 4))) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ t : ℕ, 1 ≤ t → (1 / ε) ^ (4 / γ ^ 2) ≤ (t : ℝ) → G t ≤ ε) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ t : ℕ, 1 ≤ t → (1 / ε) ^ (32 / γ ^ 2) ≤ (t : ℝ) → G t ≤ ε) := by sorry

end FoundationsML.MultiClass
