-- Prove2me | Theorems.hex_69.hex_d6.Thm_BOLDSelect_Balance_sampleMean_lil_gaussian
-- name    : BOLDSelect.Balance.sampleMean_lil_gaussian
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:18:53.930176+00:00
-- url     : https://prove2.me/theorems/69d6b007-d133-5978-a515-8de2f7c293d6
-- title:
--   LIL rate for normal sample means: $|\bar Y_k-m|\le(1+\varepsilon)\sqrt{2\lambda^2\log\log k/k}$ eventually
-- statement:
--   Law-of-the-iterated-logarithm rate for normal sample means: the running average of i.i.d. normal observations deviates from its mean by at most $(1+\varepsilon)\sqrt{2\lambda^2\log\log k/k}$ for all large $k$, almost surely.
--
--   Let $Y_0,Y_1,\dots$ be independent random variables on a probability space, each with normal law $\mathcal N(m,\lambda^2)$, $\lambda^2>0$. Write $\bar Y_k=\frac1k\sum_{j<k}Y_j$ for the sample mean of the first $k$ observations. Then for every $\varepsilon>0$, almost surely,
--
--   $$
--   |\bar Y_k-m|\le(1+\varepsilon)\sqrt{\frac{2\lambda^2\log\log k}{k}}\qquad\text{for all sufficiently large }k .
--   $$
--
--   In the source, the proof outlines of Theorems 3 and 4 (pp. 3374–3375) rest on bounds of order $O(\sqrt{n\log\log n})$ on the number of periods between two samples of interest. They also rest on increments $|u^n_{x^*,x}-u^{n+m}_{x^*,x}|=O(\sqrt{\log\log n/n})$ of the solutions of (10). Both come from the law of the iterated logarithm for the sample means $\theta^n_x$. This lemma supplies that rate for normal sampling distributions, the setting of the source's normal-case discussion (Chen and Ryzhov 2019b, cited on p. 3375). It is the upper half of the law of the iterated logarithm for $\bar Y_k$, with the sharp constant.
--
--   **Formalization Note** The variance is a nonnegative real `v` with `0 < v`. The bound is stated in the eventual form ("for all sufficiently large $k$") rather than as a $\limsup$. When $\log\log k<0$ the right-hand side is $\sqrt{\cdot}$ of a negative number, which is $0$ in Lean; only large $k$ matter.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, proof outlines of Theorems 3 and 4, pp. 3374-3375 (O(sqrt(n loglog n)) bounds and |u^n - u^{n+m}| = O(sqrt(loglog n / n))); normal case, Chen and Ryzhov (2019b), cited p. 3375. Tool: Azuma (1967), Weighted sums of certain dependent random variables, Tohoku Math. J. 19, Theorem 2, p. 362.

import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace BOLDSelect.Balance

theorem sampleMean_lil_gaussian {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (m : ℝ) (v : ℝ≥0) (hv : 0 < v) (Y : ℕ → Ω → ℝ)
    (hY : ∀ k, Measurable (Y k)) (hind : iIndepFun Y P)
    (hlaw : ∀ k, P.map (Y k) = gaussianReal m v) (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop,
      |(∑ j ∈ Finset.range k, Y j ω) / k - m|
        ≤ (1 + ε) * Real.sqrt (2 * v * Real.log (Real.log k) / k) := by sorry

end BOLDSelect.Balance
