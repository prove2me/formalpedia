-- Prove2me | Theorems.hex_5d.hex_1d.Thm_MetricTSPSublinear_lemma_9_1_markov_step
-- name    : MetricTSPSublinear.lemma_9_1_markov_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:24:25.898206+00:00
-- url     : https://prove2.me/theorems/5d1d6f08-9965-5dc7-bf03-d50559af9575
-- title:
--   Proof of Lemma 9.1: Markov step, $L-\tau\ge 3M/4$ with probability $\ge 1-4c$
-- statement:
--   The Markov step in the **proof of Lemma 9.1** of Azarmehr–Behnezhad (Section 9.3): "Since $L-\tau\le M$, we can apply Markov's inequality to $M-L+\tau$. The expectation bound above and $D\le\varepsilon M$ then give $L-\tau\ge3M/4$ with probability at least $5/6$, when $\varepsilon$ is chosen sufficiently small."
--
--   **Statement.** Let $\omega$ be uniform on a finite nonempty sample space $\Omega$, and let $X(\omega)$ be a real random variable (in the paper, $X=L-\tau$ over the random cell decomposition). Let $M\ge0$ and $c\ge0$. If
--   $$
--   X(\omega)\le M\ \text{ for all }\omega\qquad\text{and}\qquad\mathbb E[X]\ge(1-c)M,
--   $$
--   then
--   $$
--   \Pr\Big[X<\frac{3M}{4}\Big]\;\le\;4c.
--   $$
--   In the paper, Lemma 8.1 and $D\le\varepsilon M$ give $\mathbb E[L-\tau]\ge K-c_1D-c_2\varepsilon\widehat M\ge(1-c)M$ with $c=O(\varepsilon)$. Choosing $\varepsilon$ small enough that $4c\le1/6$ yields the paper's probability $5/6$.
--
--   **Formalization Note** The probability is the fraction of $\omega\in\Omega$; the claim is stated as $\#\{\omega: X(\omega)<3M/4\}\le4c\,|\Omega|$, and the expectation is $\frac{1}{|\Omega|}\sum_\omega X(\omega)$.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 9.3, Proof of Lemma 9.1, Markov step (p.42)

import Mathlib

namespace MetricTSPSublinear

theorem lemma_9_1_markov_step {Ω : Type} [Fintype Ω] [Nonempty Ω] (X : Ω → ℝ) (M c : ℝ)
    (hM : 0 ≤ M) (hc : 0 ≤ c) (hX : ∀ ω, X ω ≤ M)
    (havg : (1 - c) * M ≤ (∑ ω, X ω) / Fintype.card Ω) :
    ((Finset.univ.filter (fun ω => X ω < 3 * M / 4)).card : ℝ) ≤ 4 * c * Fintype.card Ω := by sorry

end MetricTSPSublinear
