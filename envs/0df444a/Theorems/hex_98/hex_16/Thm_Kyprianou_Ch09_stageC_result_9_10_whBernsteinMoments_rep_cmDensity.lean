-- Prove2me | Theorems.hex_98.hex_16.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_cmDensity
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_cmDensity
-- status  : Open
-- author  : @pageman
-- created : 2026-12-03T02:15:16.239071+00:00
-- url     : https://prove2.me/theorems/981654c4-6e5f-50e5-991f-6392807e1501
-- title:
--   Result 9.10, Wiener-Hopf build N3: the supremum law is an exponential mixture
-- statement:
--   Node N3 of the Wiener–Hopf build behind Theorem 9.10 of Kyprianou (2006), Chapter 9: the completely monotone density of the supremum law, in the two forms the moment extraction consumes. Given the factorisation package of node N1 as a hypothesis, the law of $Y = \bar X_{e_q}$ is an atom $a = P(Y = 0)$ at zero plus an exponential mixture with mixing measure $\rho_0$ on $(0, \infty)$ of mass at most $1$: for $\theta \ge 0$, $$\mathbb{E}[e^{-\theta Y}] = a + \int_0^\infty \frac{1}{1 + \theta t} \, \rho_0(dt),$$ and for $y > 0$, $$P(Y > y) = \int_0^\infty e^{-y/t} \, \rho_0(dt).$$ This is the exact point where complete monotonicity enters the build: the analytic properties of the Wiener–Hopf factor $\varphi^+$ on the Laplace half-plane, transferred through Bernstein's representation theorem (node N2). The Hankel obstruction (a deterministic $Y \equiv 1$ admits no such $\rho_0$) shows this node cannot be bypassed by moment data alone.
-- source:
--   Kyprianou (2006), Chapter 9, Theorem 9.10 context; node N3 of the WORMHOLE/MDL v1.1 decomposition of stageC_result_9_10_whBernsteinMoments_rep, 2026-12-03.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_cmDensity :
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
    (hFact : ∃ b variance : ℝ, (0 ≤ variance ∧
      ∀ θ : ℝ,
        Integrable (fun y : ℝ => Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)) - 1 - Complex.I * (θ : ℂ) * (y : ℂ) * (if |y| < 1 then (1 : ℂ) else 0)) jumpMeasure ∧
        ∀ t : ℝ≥0,
          (∫ ω, Complex.exp (Complex.I * (θ : ℂ) * (X t ω : ℂ)) ∂P) =
          Complex.exp ((t : ℝ) * (Complex.I * (b : ℂ) * (θ : ℂ) -
            (variance : ℂ) * (θ : ℂ) ^ 2 / 2 +
            ∫ y, (fun y : ℝ => Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)) - 1 - Complex.I * (θ : ℂ) * (y : ℂ) * (if |y| < 1 then (1 : ℂ) else 0)) y ∂jumpMeasure))) ∧
      ∃ φp φm : ℝ → ℂ, (∀ θ : ℝ, 0 ≤ θ →
        (∫ pair, Complex.exp (-(θ : ℂ) * (B1.expMaximum X e pair : ℂ)) ∂(P.prod ν)) = φp θ ∧
        (∫ pair, Complex.exp (-(θ : ℂ) * ((X (WithTop.untopD 0 (e pair.2)) pair.1 - B1.expMaximum X e pair : ℝ) : ℂ)) ∂(P.prod ν)) = φm θ ∧
        φp θ * φm θ = (q : ℂ) / ((q : ℂ) - (-(b : ℂ) * (θ : ℂ) + (variance : ℂ) * (θ : ℂ) ^ 2 / 2 +
          ∫ y, (Complex.exp (-(θ : ℂ) * (y : ℂ)) - 1 + (θ : ℂ) * (y : ℂ) * (if |y| < 1 then (1 : ℂ) else 0)) ∂jumpMeasure)))),
    ∃ a : ℝ, ∃ rho0 : Measure ℝ, 0 ≤ a ∧ a ≤ 1 ∧
      rho0 (Set.Ici 0) ≤ 1 ∧ rho0 (Set.Iic 0) = 0 ∧
      (∀ θ : ℝ, 0 ≤ θ → (∫ pair, Real.exp (-θ * B1.expMaximum X e pair) ∂(P.prod ν)) =
        a + ∫ t in Set.Ioi (0 : ℝ), (1 + θ * t)⁻¹ ∂rho0) ∧
      (∀ y : ℝ, 0 < y → ((P.prod ν) {pair : Ω × E | y < B1.expMaximum X e pair}).toReal =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-y / t) ∂rho0) := by
  sorry

end Kyprianou.Ch09
