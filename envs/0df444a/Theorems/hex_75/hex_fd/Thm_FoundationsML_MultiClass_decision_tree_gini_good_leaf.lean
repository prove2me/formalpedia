-- Prove2me | Theorems.hex_75.hex_fd.Thm_FoundationsML_MultiClass_decision_tree_gini_good_leaf
-- name    : FoundationsML.MultiClass.decision_tree_gini_good_leaf
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:57:04.386497+00:00
-- url     : https://prove2.me/theorems/75fd2fbb-f674-5718-8099-df9acf488d5f
-- title:
--   Kearns–Mansour Theorem 8, Eqs. (37)–(39): a leaf whose Gini drop is $\ge\gamma^2G_t^3/(128t)$
-- statement:
--   This is the leaf-selection step, Eqs. (37)–(39), in the proof of Theorem 8 of Kearns and Mansour, *On the boosting ability of top-down decision tree learning algorithms* (STOC 1996; JCSS 1999), p. 11. It is for the Gini criterion $G(q)=4q(1-q)$. Combined with Lemma 5 of the paper, it yields the recurrence (40), $G_{t+1}\le G_t-\gamma^2G_t^3/(128t)$. The chapter notes of Chapter 9 of Mohri, Rostamizadeh and Talwalkar cite this result.
--
--   **Setting.** A decision tree after $t\ge1$ splits has at most $t$ leaves (the formal statement allows any number $n\le t$). Leaf $\ell$ is reached with probability $w(\ell)\ge0$, where $\sum_\ell w(\ell)=1$, and has positive-label probability $q(\ell)\in[0,1]$. The training error and the Gini potential of the tree are
--   $$\epsilon_t=\sum_\ell w(\ell)\min\{q(\ell),1-q(\ell)\},\qquad G_t=\sum_\ell w(\ell)\,4q(\ell)(1-q(\ell)).$$
--   Let $\gamma\in\mathbb R$.
--
--   **Statement.**
--   1. $G_t\le4\epsilon_t$ and $\epsilon_t\le G_t/2$.
--   2. There is a leaf $\ell$ with
--      - $w(\ell)\ge\epsilon_t/(2t)$,
--      - $\min\{q(\ell),1-q(\ell)\}\ge\epsilon_t/2$, and
--      - $$w(\ell)\cdot16\gamma^2\big(q(\ell)(1-q(\ell))\big)^2\;\ge\;\frac{\gamma^2G_t^3}{128\,t}.$$
--
--   By Lemma 5 of the paper, splitting this leaf with a weak hypothesis of advantage $\gamma$ reduces the potential by at least $w(\ell)\cdot16\gamma^2(q(\ell)(1-q(\ell)))^2$. That gives the recurrence (40).
--
--   **Formalization Note.** Leaves are indexed by `Fin n` with $n\le t$; the paper's "after $t$ splits" leaf count is the hypothesis $n\le t$.
-- source:
--   Kearns, Mansour, On the boosting ability of top-down decision tree learning algorithms, STOC 1996 / JCSS 58 (1999); draft https://www.cis.upenn.edu/~mkearns/papers/topdown.pdf, p. 11, proof of Theorem 8, Eqs. (37)-(39). Cited in Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., Section 9.6, p. 236

import Mathlib

namespace FoundationsML.MultiClass

theorem decision_tree_gini_good_leaf (t n : ℕ) (ht : 1 ≤ t) (hn : n ≤ t) (w q : Fin n → ℝ)
    (hw0 : ∀ l, 0 ≤ w l) (hw1 : ∑ l, w l = 1) (hq0 : ∀ l, 0 ≤ q l) (hq1 : ∀ l, q l ≤ 1)
    (γ : ℝ) :
    let ε : ℝ := ∑ l, w l * min (q l) (1 - q l)
    let G : ℝ := ∑ l, w l * (4 * q l * (1 - q l))
    G ≤ 4 * ε ∧ ε ≤ G / 2 ∧
    ∃ l, ε / (2 * t) ≤ w l ∧ ε / 2 ≤ min (q l) (1 - q l) ∧
      γ ^ 2 * G ^ 3 / (128 * t) ≤ w l * (16 * γ ^ 2 * (q l * (1 - q l)) ^ 2) := by sorry

end FoundationsML.MultiClass
