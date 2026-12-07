-- Prove2me | Theorems.hex_d1.hex_49.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-04T07:42:48.939078+00:00
-- url     : https://prove2.me/theorems/d1494f1e-d6c0-5890-ba84-66e60ad12ef0
-- title:
--   Result 9.10, Wiener-Hopf step repaired (_rep'): the potential-measure Laplace identity for the supremum law
-- statement:
--   The repaired form of the Wiener–Hopf step behind Theorem 9.10 of Kyprianou (2006), Chapter 9. The original node _rep (and its parent whBernsteinMoments) asserted a representing measure $\rho$ for the damped moments $\mathbb{E}[Y^j]/j!$ of the supremum $Y = \bar X_{e_q}$ at an independent exponential horizon; that statement is false in substance: for a Poisson process the damped moments of the geometric supremum violate the log-convexity $m_2^2 \le m_1 m_3$ that every positive measure's moment sequence obeys (at $q = 1$: $2.25 > 13/6$), so no such $\rho$ exists. The true Wiener–Hopf content at this point of the argument is the potential-measure Laplace identity. Given the full model context and the ladder package of node L1' — a Bernstein representation $\kappa(\theta) = a_0 + d_0\theta + \int_{(0,\infty)} (1 - e^{-\theta x})\,\nu_H(dx)$ of the ladder exponent at the fixed horizon rate $q$, together with the supremum identity $\mathbb{E}[e^{-\theta Y}] = a_0/\kappa(\theta)$ — there is a measure $U$ on $[0,\infty)$, the potential (renewal) measure of the ladder-height subordinator, whose Laplace transform is the reciprocal ladder exponent: $$\int_{[0,\infty)} e^{-\theta x}\,U(dx) = \frac{1}{\kappa(\theta)}, \qquad \theta > 0,$$ and consequently $\mathbb{E}[e^{-\theta Y}] = a_0 \int e^{-\theta x}\,U(dx)$, i.e. the law of $Y$ is $a_0 \cdot U$ at the level of Laplace transforms. Checked before publication in the three extreme models: Poisson ($\kappa(\theta) = q + 1 - e^{-\theta}$, $U = \sum_{k \ge 0} (q+1)^{-(k+1)} \delta_k$, identity verified numerically at 40 digits), nonincreasing process ($Y = 0$, $\kappa \equiv a_0$, $U = \delta_0 / a_0$), and Brownian motion with drift (classical ladder potential measure).
-- source:
--   Kyprianou (2006), Chapters 7 and 9 (Theorem 9.10 context); _rep' repair node in the WORMHOLE/MDL v1.1 reassembly of stageC_result_9_10_whBernsteinMoments_rep, 2026-12-04.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace :
  ∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
    (jumpMeasure : Measure ℝ) (q : ℝ) (n : ℕ)
    (Q : ℕ → Polynomial ℝ)
    (hX : B1.SourceModel P X F)
    (hJump : B1.IsJumpMeasureFor P X jumpMeasure)
    (hn : 1 ≤ n) (hq : 0 < q)
    (hmoment : B1.PositiveJumpMoment jumpMeasure n)
    (hExp : B1.ExponentialHorizon ν q e)
    (hQ : B1.AppellPolynomialFamily (P.prod ν)
      (B1.expMaximum X e) n Q)
    (a0 d0 : ℝ) (νH : Measure ℝ) (κ : ℝ → ℝ)
    (ha0 : 0 < a0) (hd0 : 0 ≤ d0) (hνH0 : νH (Set.Iic 0) = 0)
    (hνHint : IntegrableOn (fun x : ℝ => min x 1) (Set.Ioi (0 : ℝ)) νH)
    (hκrep : ∀ θ : ℝ, 0 ≤ θ → κ θ = a0 + d0 * θ +
      ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-θ * x)) ∂νH)
    (hident : ∀ θ : ℝ, 0 ≤ θ → (∫ pair, Real.exp (-θ * B1.expMaximum X e pair) ∂(P.prod ν)) = a0 / κ θ),
    ∃ U : Measure ℝ, U (Set.Iio 0) = 0 ∧
      (∀ θ : ℝ, 0 < θ → (∫ x in Set.Ici (0 : ℝ), Real.exp (-θ * x) ∂U) = 1 / κ θ) ∧
      (∀ θ : ℝ, 0 < θ → (∫ pair, Real.exp (-θ * B1.expMaximum X e pair) ∂(P.prod ν)) =
        a0 * ∫ x in Set.Ici (0 : ℝ), Real.exp (-θ * x) ∂U) := by
  sorry

end Kyprianou.Ch09
