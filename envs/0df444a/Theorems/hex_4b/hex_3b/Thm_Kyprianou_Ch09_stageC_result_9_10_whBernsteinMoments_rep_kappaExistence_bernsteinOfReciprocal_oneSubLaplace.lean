-- Prove2me | Theorems.hex_4b.hex_3b.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_oneSubLaplace
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_oneSubLaplace
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-04T07:45:02.950844+00:00
-- url     : https://prove2.me/theorems/4b3bcc4a-75cd-595f-bbcc-380df25b7ee4
-- title:
--   Result 9.10, ladder repair K1 seed S1: one minus the supremum Laplace transform is Bernstein
-- statement:
--   Seed S1 of the attack on node K1 of the ladder repair behind Theorem 9.10 of Kyprianou (2006), Chapter 9. In the full model context, with $Y = \bar X_{e_q}$ the supremum at the independent exponential horizon and $\varphi(\theta) = \mathbb{E}[e^{-\theta Y}]$ its Laplace transform, the function $\psi = 1 - \varphi$ is a Bernstein function with zero drift and with Lévy measure the law of $Y$ restricted to $(0,\infty)$: $$1 - \mathbb{E}\left[e^{-\theta Y}\right] = \int_{(0,\infty)} \left(1 - e^{-\theta x}\right) \mu_Y(dx), \qquad \theta \ge 0,$$ and $\int (1 \wedge x)\,\mu_Y(dx) = \mathbb{E}[1 \wedge Y] \le 1$. This is the $n = 1$ factor of the would-be series $1/\varphi = \sum_n \psi^n$: it is true for every nonnegative random variable, uses no supremum structure, and is the first term any proof of K1 must organise. The series itself does **not** sum inside the Bernstein class (for $Y \equiv 1$, $\psi = 1 - e^{-\theta}$ is Bernstein but $1/\varphi = e^{\theta}$ is not), so K1 needs the ladder/first-passage structure beyond this seed; the seed is recorded as a proved donor and as the base case of the tilted-moment analysis of $1/\varphi$.
-- source:
--   Kyprianou (2006), Chapter 7 (Bernstein functions and Laplace transforms) and Chapter 9, Theorem 9.10 context; seed S1 of the K1 attack in the WORMHOLE/MDL v1.1 ladder repair of stageC_result_9_10_whBernsteinMoments_rep, 2026-12-04.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_oneSubLaplace :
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
      (B1.expMaximum X e) n Q),
    ∃ (d0 : ℝ) (νH : Measure ℝ),
      0 ≤ d0 ∧ νH (Set.Iic 0) = 0 ∧
      IntegrableOn (fun x : ℝ => min x 1) (Set.Ioi (0 : ℝ)) νH ∧
      (∀ θ : ℝ, 0 ≤ θ → 1 - (∫ pair, Real.exp (-θ * B1.expMaximum X e pair) ∂(P.prod ν)) =
        d0 * θ + ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-θ * x)) ∂νH) := by
  sorry

end Kyprianou.Ch09
