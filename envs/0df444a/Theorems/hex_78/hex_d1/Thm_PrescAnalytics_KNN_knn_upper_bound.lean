-- Prove2me | Theorems.hex_78.hex_d1.Thm_PrescAnalytics_KNN_knn_upper_bound
-- name    : PrescAnalytics.KNN.knn_upper_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:22:52.277897+00:00
-- url     : https://prove2.me/theorems/78d19da3-40cf-5cba-81a6-3cfd59b2cd8f
-- title:
--   Upper half of Walk's strong law for kNN regression: $\limsup_N \sum_i w_{N,i}(x)g(y^i)\le E[g(Y)\mid X=x]$ for $g\ge0$
-- statement:
--   Let $(x^i,y^i)_{i\ge0}$ be i.i.d. with law $\mu$ on $\mathbb R^{d_x}\times\mathbb R^{d_y}$, let $\mu_X$ be the law of $X$ and $\mu_{Y|x}$ the conditional law of $Y$ given $X=x$ (the disintegration of $\mu$). Let $C>0$, $0<\delta<1$, $k_N=\min\{\lceil CN^\delta\rceil,N-1\}$, and let $w_{N,i}(x)$ be the kNN weights (12) with lower-index-first tie breaking. Let $g:\mathbb R^{d_y}\to[0,\infty)$ be measurable with $E[g(Y)]<\infty$. Then for $\mu_X$-a.e. $x$, almost surely, for every $\eta>0$ and all sufficiently large $N$,
--
--   $$\sum_{i=0}^{N-1} w_{N,i}(x)\,g(y^i)\le \int g\,d\mu_{Y|x}+\eta .$$
--
--   This is the upper half of the strong universal pointwise consistency of kNN regression (Walk 2010, Theorem 5). Applied to $g=h^{\pm}$ and to $g=M-\min(h^{\pm},M)$, together with the fact that the weights sum to one, it yields the full strong law $\sum_i w_{N,i}(x)h(y^i)\to E[h(Y)\mid X=x]$.
-- source:
--   Walk, Strong laws of large numbers and nonparametric estimation (2010), Theorem 5, p. 24 (proof in Walk, J. Multivariate Anal. 99 (2008)); used in Bertsimas–Kallus arXiv:1402.5481v4, proof of Theorem 15, p. 47

import Mathlib
import Definitions.hex_c0.hex_ca.Def_PrescAnalytics_KNN_Basic

open MeasureTheory ProbabilityTheory Filter Topology
namespace PrescAnalytics.KNN

theorem knn_upper_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {dx dy : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))) [IsProbabilityMeasure μ]
    (S : ℕ → Ω → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))
    (hS_meas : ∀ i, Measurable (S i)) (hS_indep : iIndepFun S P)
    (hS_law : ∀ i, P.map (S i) = μ)
    (C δ : ℝ) (hC : 0 < C) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (g : EuclideanSpace ℝ (Fin dy) → ℝ) (hg_meas : Measurable g) (hg_nn : ∀ y, 0 ≤ g y)
    (hg_int : Integrable (fun p => g p.2) μ) :
    ∀ᵐ x ∂(μ.map Prod.fst), ∀ᵐ ω ∂P, ∀ η > 0, ∀ᶠ N in atTop,
      weightedMean (knnWeight C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2) g N
        ≤ (∫ y, g y ∂(μ.condKernel x)) + η := by sorry

end PrescAnalytics.KNN
