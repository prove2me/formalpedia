-- Prove2me | Theorems.hex_7d.hex_7b.Thm_FoundationsML_MultiClass_decision_tree_entropy_split_drop
-- name    : FoundationsML.MultiClass.decision_tree_entropy_split_drop
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:07:17.097748+00:00
-- url     : https://prove2.me/theorems/7d7b4b41-49f2-5e96-a705-273f495bc7cc
-- title:
--   Entropy split drop $\Delta_H(q,\tau)\ge\gamma^2q(1-q)$ (Kearns–Mansour Lemma 6, Eqs. (24)–(27))
-- statement:
--   This is the final step (24)–(27) of the proof of Lemma 6 of Kearns and Mansour, *On the boosting ability of top-down decision tree learning algorithms* (STOC 1996; JCSS 1999), p. 10, for the entropy criterion $G(q)=H(q)$. The chapter notes of Chapter 9 of Mohri, Rostamizadeh and Talwalkar cite this paper.
--
--   **Setting.** Let $q\in(0,1)$ be the fraction of positive examples at a leaf. Let $\gamma\in[0,1/2]$ be the advantage of the weak hypothesis. Let $\tau\in[0.4,0.6]$ be the split proportion; by Lemma 4 of the source, the minimizing $\tau$ lies in this interval. With the constrained choice
--   $$\delta=\frac{\gamma q(1-q)}{\tau(1-\tau)},$$
--   Lemma 3 of the source applied to the entropy gives the lower bound (24) on the drop $\Delta=\Delta_H(q,\tau,\delta)$:
--   $$\Delta\ge\frac{\tau(1-\tau)\delta^2}{2q(1-q)}-\frac{\tau(1-\tau)(1-2\tau)\delta^3(1-2q)}{6(q(1-q))^2}.$$
--
--   **Statement.** Under these assumptions,
--   $$\Delta\ge\gamma^2q(1-q).$$
--   This is Eq. (22) of Lemma 6. Substituting $\delta$ turns (24) into (25); the facts $\tau(1-\tau)\le1/4$, $|1-2q|\le1$, $|1-2\tau|\le0.2$ and $\gamma\le1/2$ then give (26)–(27).
--
--   Lemma 6 says that a split of a leaf with the entropy criterion decreases the potential by at least $\gamma^2q(1-q)$ per unit of weight. This is the local drop that feeds the recurrence (42) of Theorem 9.
--
--   **Formalization Note.** The drop $\Delta$ is an arbitrary real number satisfying the Taylor lower bound (24), which is taken as a hypothesis. The statement isolates the substitution-and-bounding step of the source.
-- source:
--   Kearns, Mansour, On the boosting ability of top-down decision tree learning algorithms, STOC 1996 / JCSS 58 (1999); draft https://www.cis.upenn.edu/~mkearns/papers/topdown.pdf, p. 10, Lemma 6, Eqs. (22)-(27). Cited in Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., Section 9.6

import Mathlib

namespace FoundationsML.MultiClass

theorem decision_tree_entropy_split_drop (γ q τ Δ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 2) (hq0 : 0 < q) (hq1 : q < 1)
    (hτ0 : 2 / 5 ≤ τ) (hτ1 : τ ≤ 3 / 5)
    (hΔ : Δ ≥ τ * (1 - τ) * (γ * q * (1 - q) / (τ * (1 - τ))) ^ 2 / (2 * q * (1 - q)) -
      τ * (1 - τ) * (1 - 2 * τ) * (γ * q * (1 - q) / (τ * (1 - τ))) ^ 3 * (1 - 2 * q) /
        (6 * (q * (1 - q)) ^ 2)) :
    Δ ≥ γ ^ 2 * q * (1 - q) := by sorry

end FoundationsML.MultiClass
