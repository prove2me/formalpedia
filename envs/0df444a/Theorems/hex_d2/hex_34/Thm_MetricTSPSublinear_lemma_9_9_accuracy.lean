-- Prove2me | Theorems.hex_d2.hex_34.Thm_MetricTSPSublinear_lemma_9_9_accuracy
-- name    : MetricTSPSublinear.lemma_9_9_accuracy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:28:14.991056+00:00
-- url     : https://prove2.me/theorems/d2341dd3-a901-58b8-9ddc-6799e354ce02
-- title:
--   Lemma 9.9: accuracy of the sampled RGMM matching-size estimate
-- statement:
--   The accuracy guarantee of **Lemma 9.9** of Azarmehr–Behnezhad (Behnezhad, FOCS 2021, Theorem 1.3): "Let $G$ be an unweighted graph on $N$ vertices … and let $\mu(G)$ denote its maximum matching size. For any $\varepsilon>0$, there is an algorithm that … with high probability, returns an estimate $\widehat\mu$ satisfying $\frac{\mu(G)}{2}-\varepsilon N\le\widehat\mu\le\mu(G)$." The paper describes the algorithm as estimating "the expected size of a randomized greedy maximal matching by sampling vertices and determining whether they are matched."
--
--   This theorem is the statistical part of that guarantee: how vertex samples turn into the estimate. The local exploration that decides whether a sampled vertex is matched, and its running time, are not part of it.
--
--   **Setting.**
--
--   1. $G$ has $N>0$ vertices and maximum matching size $\mu$. The expected size $m$ of the randomized greedy maximal matching (RGMM) satisfies
--   $$\frac{\mu}{2}\le m\le\mu,$$
--   because every maximal matching has between $\mu/2$ and $\mu$ edges (published as `RandomGreedyMIS.gm_card_bounds`).
--   2. $X_1,X_2,\dots$ are independent $\{0,1\}$-valued random variables. $X_i=1$ says that the $i$-th sampled vertex (uniform, with a fresh random order) is matched in the RGMM. The RGMM has $2|M|$ matched vertices, so $\mathbb E[X_i]=2m/N$.
--   3. With $k\ge1$ samples and $\varepsilon>0$, the output is
--   $$\widehat\mu=\frac{N}{2k}\sum_{i=1}^kX_i-\frac{\varepsilon N}{2}.$$
--
--   **Claim.**
--   $$\mathbb P\Big[\text{not }\Big(\frac{\mu}{2}-\varepsilon N\le\widehat\mu\le\mu\Big)\Big]\le2e^{-2k\varepsilon^2}.$$
--
--   So $k=O(\varepsilon^{-2}\log n)$ samples give the Lemma 9.9 guarantee with high probability. Claim 9.10 applies it with $\varepsilon'=\varepsilon U^*/(16|U|)$ on the peeled conflict graph.
--
--   **Formalization Note** Samples are indexed by $i\in\{0,\dots,k-1\}$. The failure event is written as the negation of the two-sided bound.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 9.2.2, Lemma 9.9 and the 'RGMM Phase' paragraph (p.40); Behnezhad, Time-optimal sublinear algorithms for matching and vertex cover, FOCS 2021, Theorem 1.3

import Mathlib

namespace MetricTSPSublinear

theorem lemma_9_9_accuracy {Ω : Type} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (k : ℕ) (hk : 0 < k) (X : ℕ → Ω → ℝ)
    (N μ m ε : ℝ) (hN : 0 < N) (hε : 0 < ε)
    (hind : ProbabilityTheory.iIndepFun X P) (hmeas : ∀ i, Measurable (X i))
    (hbin : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 2 * m / N) (hm : μ / 2 ≤ m ∧ m ≤ μ) :
    P.real {ω | ¬ (μ / 2 - ε * N ≤ N / (2 * k) * (∑ i ∈ Finset.range k, X i ω) - ε * N / 2 ∧
        N / (2 * k) * (∑ i ∈ Finset.range k, X i ω) - ε * N / 2 ≤ μ)}
      ≤ 2 * Real.exp (-2 * k * ε ^ 2) := by sorry

end MetricTSPSublinear
