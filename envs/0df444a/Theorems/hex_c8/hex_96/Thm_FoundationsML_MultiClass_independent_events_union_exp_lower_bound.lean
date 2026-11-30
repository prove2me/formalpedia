-- Prove2me | Theorems.hex_c8.hex_96.Thm_FoundationsML_MultiClass_independent_events_union_exp_lower_bound
-- name    : FoundationsML.MultiClass.independent_events_union_exp_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:44:45.110508+00:00
-- url     : https://prove2.me/theorems/c89637ae-5932-5d70-8c09-161eaaeaa826
-- title:
--   Independent events: $\mu(\bigcup_{k\in K}A_k)\ge1-\exp(-\sum_{k\in K}a_k)$ when $\mu(A_k)\ge a_k$ (Koltchinskii–Panchenko, proof of Prop. 1)
-- statement:
--   The last step of Koltchinskii and Panchenko's proof of Proposition 1 turns per-coordinate lower bounds into a lower bound for the probability that at least one coordinate is bad. They write $1-\prod_{k\in K}\big(1-cn^{-1/2}e^{-4n\gamma_k^2}\big)\ge1-\exp\big(-\sum_{k\in K}cn^{-1/2}e^{-4n\gamma_k^2}\big)$. This is the following general fact about independent events.
--
--   Let $(\Omega,\mathcal A,\mu)$ be a probability space and let $(A_k)_{k\in\iota}$ be mutually independent measurable events. Let $K\subseteq\iota$ be finite, and let $a_k\le\mu(A_k)$ for $k\in K$. Then
--   $$
--   \mu\Big(\bigcup_{k\in K}A_k\Big)\ \ge\ 1-\exp\Big(-\sum_{k\in K}a_k\Big).
--   $$
--
--   In the proposition, $A_k$ is the event that the $k$-th coordinate violates the would-be margin bound. Independence comes from the independent Rademacher coordinates. When $\sum_{k\in K}a_k\to\infty$, the union has probability tending to $1$.
--
--   **Formalization Note** Mutual independence is Mathlib's `ProbabilityTheory.iIndepSet`, which also implies that $\mu$ is a probability measure. The $a_k$ are arbitrary reals; negative values only weaken the bound.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 2, proof of Proposition 1, p. 10: '1 - prod_{k in K}(1 - c n^{-1/2} exp(-4 n gamma_k^2)) >= 1 - exp(-sum_{k in K} c n^{-1/2} exp(-4 n gamma_k^2))' for the independent coordinate events

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory
theorem independent_events_union_exp_lower_bound {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : ι → Set Ω)
    (hAm : ∀ k, MeasurableSet (A k)) (hA : iIndepSet A μ) (K : Finset ι) (a : ι → ℝ)
    (ha : ∀ k ∈ K, a k ≤ μ.real (A k)) :
    1 - Real.exp (-∑ k ∈ K, a k) ≤ μ.real (⋃ k ∈ K, A k) := by sorry

end FoundationsML.MultiClass
