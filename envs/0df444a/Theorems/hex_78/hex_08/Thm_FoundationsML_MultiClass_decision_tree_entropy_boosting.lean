-- Prove2me | Theorems.hex_78.hex_08.Thm_FoundationsML_MultiClass_decision_tree_entropy_boosting
-- name    : FoundationsML.MultiClass.decision_tree_entropy_boosting
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:50:05.15113+00:00
-- url     : https://prove2.me/theorems/7808d523-7b22-52d8-8530-e66a57956646
-- title:
--   Boosting with the entropy criterion (Kearns–Mansour Theorem 9, corrected constant)
-- statement:
--   This is Theorem 9 of Kearns and Mansour, *On the boosting ability of top-down decision tree learning algorithms* (STOC 1996; JCSS 1999), p. 12, for the entropy splitting criterion. It is assembled from the leaf-level reduction (42), Jensen's inequality, and the corrected inverse-entropy bound $H^{-1}(y)\ge y/(2\log_2(4/y))$. The chapter notes of Chapter 9 of Mohri, Rostamizadeh and Talwalkar cite this result.
--
--   **Setting.** After $t$ splits, the tree has finitely many leaves $\ell$, with weights $w_t(\ell)\ge0$ summing to $1$. Each leaf has a fraction $q_t(\ell)\in[0,1]$ of positive examples. Let
--   $$H(x)=-x\log_2x-(1-x)\log_2(1-x)$$
--   be the binary entropy with $H(1/2)=1$. The potential and the training error of the tree are
--   $$G_t=\sum_\ell w_t(\ell)\,H(q_t(\ell)),\qquad \epsilon_t=\sum_\ell w_t(\ell)\min\{q_t(\ell),1-q_t(\ell)\}.$$
--   The Weak Hypothesis Assumption with advantage $\gamma\in(0,1]$ yields Eq. (42) of the source: for every $t\ge1$,
--   $$G_{t+1}\le G_t-\frac{\gamma^2\epsilon_t}{2t}.$$
--
--   **Statement.** For every $\epsilon\in(0,1]$ and every $t\ge1$ with
--   $$t\ge\Big(\frac1\epsilon\Big)^{4\log_2(4/\epsilon)/\gamma^2},$$
--   we have $\epsilon_t\le G_t\le\epsilon$. In particular, the training error of the tree is at most $\epsilon$.
--
--   This is the source's bound $t\ge(1/\epsilon)^{c\log(1/\epsilon)/\gamma^2}$ with the explicit constant $c=4$, written with $\log_2(4/\epsilon)$ in place of $\log(1/\epsilon)$. The printed proof relies on the false inequality $H^{-1}(y)\ge y/(2\log(2/y))$; with the corrected bound, the conclusion of Theorem 9 holds.
--
--   **Formalization Note.** The leaves at time $t$ are indexed by `Fin (n t)`, and the statement uses no tree data structure. It takes Eq. (42) as a hypothesis, because that is the only information about the splits used in the source's proof of Theorem 9.
-- source:
--   Kearns, Mansour, On the boosting ability of top-down decision tree learning algorithms, STOC 1996 / JCSS 58 (1999); draft https://www.cis.upenn.edu/~mkearns/papers/topdown.pdf, p. 12, Theorem 9, Eqs. (41)-(44) (with corrected inverse-entropy bound). Cited in Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., Section 9.6

import Mathlib

namespace FoundationsML.MultiClass

theorem decision_tree_entropy_boosting (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (n : ℕ → ℕ)
    (w q : (t : ℕ) → Fin (n t) → ℝ) (hw0 : ∀ t l, 0 ≤ w t l) (hw1 : ∀ t, ∑ l, w t l = 1)
    (hq0 : ∀ t l, 0 ≤ q t l) (hq1 : ∀ t l, q t l ≤ 1)
    (hstep : ∀ t, 1 ≤ t →
      ∑ l, w (t + 1) l * (-q (t + 1) l * Real.logb 2 (q (t + 1) l) -
          (1 - q (t + 1) l) * Real.logb 2 (1 - q (t + 1) l)) ≤
        ∑ l, w t l * (-q t l * Real.logb 2 (q t l) - (1 - q t l) * Real.logb 2 (1 - q t l)) -
          γ ^ 2 * (∑ l, w t l * min (q t l) (1 - q t l)) / (2 * t)) :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ t : ℕ, 1 ≤ t →
      (1 / ε) ^ (4 * Real.logb 2 (4 / ε) / γ ^ 2) ≤ (t : ℝ) →
      ∑ l, w t l * min (q t l) (1 - q t l) ≤
          ∑ l, w t l * (-q t l * Real.logb 2 (q t l) - (1 - q t l) * Real.logb 2 (1 - q t l)) ∧
        ∑ l, w t l * (-q t l * Real.logb 2 (q t l) - (1 - q t l) * Real.logb 2 (1 - q t l)) ≤ ε := by sorry

end FoundationsML.MultiClass
