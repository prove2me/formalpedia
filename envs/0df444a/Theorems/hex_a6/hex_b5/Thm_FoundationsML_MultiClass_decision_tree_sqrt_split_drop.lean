-- Prove2me | Theorems.hex_a6.hex_b5.Thm_FoundationsML_MultiClass_decision_tree_sqrt_split_drop
-- name    : FoundationsML.MultiClass.decision_tree_sqrt_split_drop
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:08:17.246047+00:00
-- url     : https://prove2.me/theorems/a6b535ad-c504-5ac6-a7e4-4934ded7f9e5
-- title:
--   Split drop for $G(q)=2\sqrt{q(1-q)}$ (Kearns–Mansour Lemma 7, Eqs. (31)–(35))
-- statement:
--   This is the substitution-and-bounding step (31)–(35) in the proof of Lemma 7 of Kearns and Mansour, *On the boosting ability of top-down decision tree learning algorithms* (STOC 1996; JCSS 1999), p. 11, for the criterion $G(q)=2\sqrt{q(1-q)}$. The chapter notes of Chapter 9 of Mohri, Rostamizadeh and Talwalkar cite this paper.
--
--   **Setting.** Let $q\in(0,1)$, let $\gamma\in[0,1/2]$, and let $\tau\in[0.4,0.6]$; by Lemma 4 of the source, the minimizing $\tau$ lies in this interval. Set
--   $$\delta=\frac{\gamma q(1-q)}{\tau(1-\tau)}.$$
--   Lemma 3 of the source, applied with the derivatives (29)–(30) of $G$, gives the lower bound (31) on the drop $\Delta=\Delta_G(q,\tau,\delta)$:
--   $$\Delta\ge\frac{\tau(1-\tau)\delta^2}{2}\Big[\frac{(1-2q)^2}{2(q(1-q))^{3/2}}+\frac{2}{(q(1-q))^{1/2}}\Big]-\frac{\tau(1-\tau)(1-2\tau)\delta^3}{6}\Big[\frac{3(1-2q)^3}{4(q(1-q))^{5/2}}+\frac{3(1-2q)}{(q(1-q))^{3/2}}\Big].$$
--
--   **Statement.** Under these assumptions,
--   $$\Delta\ge\frac{\gamma^2(1-2q)^2(q(1-q))^{1/2}}{2}+2\gamma^2(q(1-q))^{3/2}.$$
--   This is the bound (28) of Lemma 7, reached in the source as (35).
--
--   This local drop is what makes the criterion $2\sqrt{q(1-q)}$ much stronger than the Gini index and the entropy. For $q$ near $0$ it is of order $\gamma^2\sqrt q$, that is, of order $\gamma^2G(q)$, and it yields the polynomial bound of Theorem 10.
--
--   **Formalization Note.** Half-integer powers are written with `Real.sqrt`: $(q(1-q))^{k/2}=\sqrt{q(1-q)}^{\,k}$. The drop $\Delta$ is an arbitrary real satisfying (31), which is taken as a hypothesis.
-- source:
--   Kearns, Mansour, On the boosting ability of top-down decision tree learning algorithms, STOC 1996 / JCSS 58 (1999); draft https://www.cis.upenn.edu/~mkearns/papers/topdown.pdf, pp. 10-11, Lemma 7, Eqs. (28)-(35). Cited in Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., Section 9.6

import Mathlib

namespace FoundationsML.MultiClass

theorem decision_tree_sqrt_split_drop (γ q τ Δ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 2) (hq0 : 0 < q) (hq1 : q < 1)
    (hτ0 : 2 / 5 ≤ τ) (hτ1 : τ ≤ 3 / 5)
    (hΔ : Δ ≥ τ * (1 - τ) * (γ * q * (1 - q) / (τ * (1 - τ))) ^ 2 / 2 *
        ((1 - 2 * q) ^ 2 / (2 * Real.sqrt (q * (1 - q)) ^ 3) + 2 / Real.sqrt (q * (1 - q))) -
      τ * (1 - τ) * (1 - 2 * τ) * (γ * q * (1 - q) / (τ * (1 - τ))) ^ 3 / 6 *
        (3 * (1 - 2 * q) ^ 3 / (4 * Real.sqrt (q * (1 - q)) ^ 5) +
          3 * (1 - 2 * q) / Real.sqrt (q * (1 - q)) ^ 3)) :
    Δ ≥ γ ^ 2 * (1 - 2 * q) ^ 2 * Real.sqrt (q * (1 - q)) / 2 +
      2 * γ ^ 2 * Real.sqrt (q * (1 - q)) ^ 3 := by sorry

end FoundationsML.MultiClass
