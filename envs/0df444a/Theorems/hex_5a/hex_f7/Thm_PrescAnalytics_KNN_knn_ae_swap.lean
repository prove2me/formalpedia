-- Prove2me | Theorems.hex_5a.hex_f7.Thm_PrescAnalytics_KNN_knn_ae_swap
-- name    : PrescAnalytics.KNN.knn_ae_swap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:22:50.164419+00:00
-- url     : https://prove2.me/theorems/5af7dbd2-47b5-5e6d-9ec1-82e8bc750e1d
-- title:
--   Swapping the quantifiers “for $\mu_X$-a.e. $x$” and “almost surely” for kNN convergence
-- statement:
--   Let $(x^i,y^i)_{i\ge0}$ be measurable random elements of $\mathbb R^{d_x}\times\mathbb R^{d_y}$ on a probability space $(\Omega,P)$, let $\mu$ be a probability measure on $\mathbb R^{d_x}\times\mathbb R^{d_y}$ with first marginal $\mu_X$ and conditional law (disintegration) $\mu_{Y|x}$, and let $h:\mathbb R^{d_y}\to\mathbb R$ be measurable. Let $\widehat m_N(x)=\sum_{i<N} w_{N,i}(x)h(y^i)$ be the kNN weighted mean with weights (12) and $k_N=\min\{\lceil CN^\delta\rceil,N-1\}$. If for $\mu_X$-a.e. $x$ we have, $P$-almost surely,
--
--   $$\widehat m_N(x)\to \int h\,d\mu_{Y|x}\quad(N\to\infty),$$
--
--   then, $P$-almost surely, the same convergence holds for $\mu_X$-a.e. $x$.
--
--   This is Fubini's theorem applied to the event of convergence, which is jointly measurable in $(\omega,x)$ because the kNN weights are built from finitely many comparisons of measurable distances.
-- source:
--   Bertsimas–Kallus, arXiv:1402.5481v4, Definition 1 (p. 18) and proof of Theorem 15 (p. 47): order of quantifiers in the Walk (2010) step

import Mathlib
import Definitions.hex_c0.hex_ca.Def_PrescAnalytics_KNN_Basic

open MeasureTheory ProbabilityTheory Filter Topology
namespace PrescAnalytics.KNN

theorem knn_ae_swap
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {dx dy : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))) [IsProbabilityMeasure μ]
    (S : ℕ → Ω → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))
    (hS_meas : ∀ i, Measurable (S i)) (C δ : ℝ)
    (h : EuclideanSpace ℝ (Fin dy) → ℝ) (hh_meas : Measurable h)
    (H : ∀ᵐ x ∂(μ.map Prod.fst), ∀ᵐ ω ∂P,
      Tendsto (fun N => weightedMean (knnWeight C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2) h N)
        atTop (𝓝 (∫ y, h y ∂(μ.condKernel x)))) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst),
      Tendsto (fun N => weightedMean (knnWeight C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2) h N)
        atTop (𝓝 (∫ y, h y ∂(μ.condKernel x))) := by sorry

end PrescAnalytics.KNN
