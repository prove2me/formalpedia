-- Prove2me | Theorems.hex_99.hex_75.Thm_PrescAnalytics_KNN_blk_deterministic
-- name    : PrescAnalytics.KNN.blk_deterministic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:39:28.689149+00:00
-- url     : https://prove2.me/theorems/9975e18f-455f-5d26-9eb4-4d213d6fb34f
-- title:
--   On good blocks at a Lebesgue point, the kNN mean is at most $\alpha^2(1+\varepsilon)(1+2\varepsilon)(L+\varepsilon)+\alpha\varepsilon$ eventually
-- statement:
--   Let $\mu$, $g\ge0$ integrable, $C>0$, $0<\delta<1$, $\alpha>1$, $\varepsilon>0$ be as before. Let $x$ be such that $\mu_X(\bar B(x,r))>0$ for all $r>0$ and
--   $$\frac{E[g(Y);\,X\in\bar B(x,r)]}{\mu_X(\bar B(x,r))}\to L\qquad(r\downarrow0).$$
--   If, along a data path, block $j$ is good for all large $j$, then for all large $N$
--   $$\sum_{i<N}w_{N,i}(x)\,g(y^i)\le\alpha^2(1+\varepsilon)(1+2\varepsilon)(L+\varepsilon)+\alpha\varepsilon .$$
--
--   For $n_j\le N<n_{j+1}$ the $k_N$ nearest neighbours all lie below the block-$j$ threshold (a lexicographic initial segment containing at least $K_j\ge k_N$ samples), so the kNN sum is dominated by the block sum $W_j<E W_j+\varepsilon K_j$; and $E W_j\le(L+\varepsilon)(n_{j+1}/n_j)((1+\varepsilon)K_j+1)$ because the threshold radius tends to $0$ and ball averages of $g$ tend to $L$.
-- source:
--   Walk (2010), Theorem 5, p. 24 (Etemadi sandwich and generalized Lebesgue density theorem)

import Mathlib
import Definitions.hex_3c.hex_aa.Def_PrescAnalytics_KNN_WalkBlocks

open MeasureTheory ProbabilityTheory Filter Topology
namespace PrescAnalytics.KNN

theorem blk_deterministic {Ω : Type*} {dx dy : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))) [IsProbabilityMeasure μ]
    (S : ℕ → Ω → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))
    (C δ α ε : ℝ) (hC : 0 < C) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hα : 1 < α) (hε : 0 < ε)
    (g : EuclideanSpace ℝ (Fin dy) → ℝ) (hg_meas : Measurable g) (hg_nn : ∀ y, 0 ≤ g y)
    (hg_int : Integrable (fun p => g p.2) μ) (x : EuclideanSpace ℝ (Fin dx)) (L : ℝ)
    (hpos : ∀ r : ℝ, 0 < r → 0 < (μ.map Prod.fst) (Metric.closedBall x r))
    (hlim : Tendsto (fun r : ℝ => (∫ p in Prod.fst ⁻¹' Metric.closedBall x r, g p.2 ∂μ) /
          ((μ.map Prod.fst) (Metric.closedBall x r)).toReal) (𝓝[>] 0) (𝓝 L))
    (ω : Ω) (hgood : ∀ᶠ j in atTop, BlkGood μ S g C δ α ε x j ω) :
    ∀ᶠ N in atTop, weightedMean (knnWeight C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2) g N
      ≤ α ^ 2 * (1 + ε) * (1 + 2 * ε) * (L + ε) + α * ε := by sorry

end PrescAnalytics.KNN
