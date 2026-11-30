-- Prove2me | Theorems.hex_a3.hex_f2.Thm_PrescAnalytics_KNN_condKernel_lebesgue_point
-- name    : PrescAnalytics.KNN.condKernel_lebesgue_point
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:22:52.187957+00:00
-- url     : https://prove2.me/theorems/a3f25110-ebf3-58b3-bc3b-e844d72214b3
-- title:
--   Lebesgue differentiation of the conditional mean $E[g(Y)\mid X=x]$ along closed balls
-- statement:
--   Let $\mu$ be a probability measure on $\mathbb R^{d_x}\times\mathbb R^{d_y}$ with first marginal $\mu_X$ and conditional law $\mu_{Y|x}$, and let $g:\mathbb R^{d_y}\to[0,\infty)$ be measurable with $\int g(y)\,\mu(dx,dy)<\infty$. Then for $\mu_X$-a.e. $x$:
--
--   1. $g$ is $\mu_{Y|x}$-integrable;
--   2. $\mu_X(\bar B(x,r))>0$ for every $r>0$;
--   3. the averages of $g(Y)$ over the event $\{X\in \bar B(x,r)\}$ converge to the conditional mean:
--   $$\lim_{r\downarrow0}\frac{\int_{\{x'\in\bar B(x,r)\}} g(y)\,\mu(dx',dy)}{\mu_X(\bar B(x,r))}=\int g\,d\mu_{Y|x}.$$
--
--   Here $\bar B(x,r)$ is the closed Euclidean ball. This is the Besicovitch–Lebesgue differentiation theorem applied to the measure $B\mapsto E[g(Y);X\in B]$, whose density with respect to $\mu_X$ is $x\mapsto\int g\,d\mu_{Y|x}$. It is the bias part of the kNN strong law.
-- source:
--   Walk (2010), proof of Theorem 5 (generalized Lebesgue density theorem), p. 24; Besicovitch differentiation theorem (e.g. Mattila, Geometry of Sets and Measures, Thm 2.12)

import Mathlib
import Definitions.hex_c0.hex_ca.Def_PrescAnalytics_KNN_Basic

open MeasureTheory ProbabilityTheory Filter Topology
namespace PrescAnalytics.KNN

theorem condKernel_lebesgue_point {dx dy : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))) [IsProbabilityMeasure μ]
    (g : EuclideanSpace ℝ (Fin dy) → ℝ) (hg_meas : Measurable g) (hg_nn : ∀ y, 0 ≤ g y)
    (hg_int : Integrable (fun p => g p.2) μ) :
    ∀ᵐ x ∂(μ.map Prod.fst),
      Integrable g (μ.condKernel x) ∧
      (∀ r : ℝ, 0 < r → 0 < (μ.map Prod.fst) (Metric.closedBall x r)) ∧
      Tendsto (fun r : ℝ => (∫ p in Prod.fst ⁻¹' Metric.closedBall x r, g p.2 ∂μ) /
          ((μ.map Prod.fst) (Metric.closedBall x r)).toReal)
        (𝓝[>] 0) (𝓝 (∫ y, g y ∂(μ.condKernel x))) := by sorry

end PrescAnalytics.KNN
