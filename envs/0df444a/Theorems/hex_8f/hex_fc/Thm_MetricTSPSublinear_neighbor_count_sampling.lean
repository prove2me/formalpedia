-- Prove2me | Theorems.hex_8f.hex_fc.Thm_MetricTSPSublinear_neighbor_count_sampling
-- name    : MetricTSPSublinear.neighbor_count_sampling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:12:42.344319+00:00
-- url     : https://prove2.me/theorems/8ffcac1c-7ffa-5bdb-bc4d-05483b056286
-- title:
--   Final estimate: sampling estimate of $|N(I)|$
-- statement:
--   The sampling estimate of $|N(I)|$ in the **Final Estimate $\widehat\tau$** paragraph of Section 9.2.2 of Azarmehr–Behnezhad: "For each execution, we estimate $|N(I)|$ up to an additive error of $\varepsilon U^*/16$, by sampling $\widetilde O(i_{\max})=\widetilde O(n^{a/10})$ representations from $U$ and checking if they are the smallest representation of a segment in $N(I)$."
--
--   **Setting.**
--
--   1. $(\Omega,\mathcal F,\mathbb P)$ is a probability space, and $k\ge1$ is the number of samples.
--   2. $A\subseteq U$ is the set of representations that are the smallest representation of a segment in $N(I)$, so $|A|=|N(I)|$.
--   3. $B_1,B_2,\dots$ are independent $\{0,1\}$-valued random variables. $B_i=1$ says that the $i$-th uniformly sampled representation lies in $A$, so $\mathbb E[B_i]=p$ with $|U|\,p=|A|$.
--   4. The estimator is
--   $$\widehat N=\frac{|U|}{k}\sum_{i=1}^kB_i .$$
--   5. $U^*>0$ is the upper bound on the number of segments, and $\varepsilon>0$.
--
--   **Claim** (Chebyshev bound).
--   $$\mathbb P\Big[\,|\widehat N-|A||\ge\frac{\varepsilon U^*}{16}\Big]\le\frac{256\,|U|\,|A|}{k\,\varepsilon^2\,U^{*2}}.$$
--
--   **Role.** With $\sigma=\varepsilon\widehat M/(100n)$ we have $U^*=2\widehat M/\sigma=200n/\varepsilon$ and $|U|=n\,i_{\max}$, while $|A|\le U^*$. The right-hand side is then at most $256\,|U|/(k\varepsilon^2U^*)=1.28\,i_{\max}/(k\varepsilon)$. So $k=O(i_{\max}/\varepsilon)$ samples give the required accuracy with constant probability, and a median over $O(\log n)$ repetitions gives it with high probability, matching the $\widetilde O(i_{\max})$ sample count of the paper. A variance-insensitive bound such as Hoeffding's would only give $\widetilde O(i_{\max}^2)$ samples. The point is that the density $|A|/|U|$ is $O(1/(\varepsilon i_{\max}))$, so the variance of each $B_i$ is small.
--
--   **Formalization Note** $|U|$, $|A|$ are real parameters `Ucard`, `Acard`, and the samples are indexed by $i\in\{0,\dots,k-1\}$.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 9.2.2, paragraph 'Final Estimate' (p.41), with sigma = eps*M/(100n) from Section 7.1.2 (p.23)

import Mathlib

namespace MetricTSPSublinear

theorem neighbor_count_sampling {Ω : Type} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (k : ℕ) (hk : 0 < k) (B : ℕ → Ω → ℝ)
    (Ucard Acard p Ustar ε : ℝ) (hU : 0 < Ustar) (hε : 0 < ε)
    (hind : ProbabilityTheory.iIndepFun B P) (hmeas : ∀ i, Measurable (B i))
    (hbin : ∀ i ω, B i ω = 0 ∨ B i ω = 1)
    (hmean : ∀ i, ∫ ω, B i ω ∂P = p) (hp : Ucard * p = Acard) :
    P.real {ω | ε * Ustar / 16 ≤ |Ucard / k * (∑ i ∈ Finset.range k, B i ω) - Acard|}
      ≤ 256 * Ucard * Acard / (k * ε ^ 2 * Ustar ^ 2) := by sorry

end MetricTSPSublinear
