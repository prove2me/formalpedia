-- Prove2me | Theorems.hex_ca.hex_13.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_cmDensityOfLadder
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_cmDensityOfLadder
-- status  : Open
-- author  : @pageman
-- created : 2026-12-03T12:57:57.163876+00:00
-- url     : https://prove2.me/theorems/ca1376a2-eb70-554d-9f7d-cf22778a5119
-- title:
--   Result 9.10, ladder build L3: the supremum law is an exponential mixture (ladder route)
-- statement:
--   Node L3 of the ladder build (route R2) behind Theorem 9.10 of Kyprianou (2006), Chapter 9: the completely monotone density of the supremum law, derived from the ladder package instead of the factorisation package. Given the ladder data of node L1 and the supremum identity of node L2, $\mathbb{E}[e^{-\theta Y}] = \kappa(q,0)/\kappa(q,\theta)$, as hypotheses, the law of $Y = \bar X_{e_q}$ is an atom $a = P(Y = 0)$ at zero plus an exponential mixture with mixing measure $\rho_0$ on $(0,\infty)$ of mass at most $1$: for $\theta \ge 0$, $$\mathbb{E}[e^{-\theta Y}] = a + \int_0^\infty \frac{1}{1 + \theta t}\,\rho_0(dt),$$ and for $y > 0$, $$P(Y > y) = \int_0^\infty e^{-y/t}\,\rho_0(dt).$$ The conclusion is verbatim that of node N3 (`cmDensity`); the hypothesis is the ladder package in place of N3's factorisation package, which cannot be discharged in general (node N1 is false for heavy negative jump tails). The mechanism: $1/\kappa(q,\theta) = \int_0^\infty e^{-s\kappa(q,\theta)}\,ds$ is the Laplace transform of the potential measure of the subordinator with exponent $\kappa(q,\cdot)$, whose Bernstein data is part of the ladder package; complete monotonicity of the survival function is then Bernstein's representation theorem applied to the potential. This is the exact point where complete monotonicity enters the ladder build.
-- source:
--   Kyprianou (2006), Chapter 9, Theorem 9.10 context; node L3 of the R2 ladder build in the WORMHOLE/MDL v1.1 reassembly of stageC_result_9_10_whBernsteinMoments_rep, 2026-12-03.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_cmDensityOfLadder :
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
    (H : ℝ≥0 → Ω → ℝ) (κ : ℝ → ℝ → ℝ) (a0 d0 : ℝ) (νH : Measure ℝ)
    (hLad : LevyFoundations.IsLevyProcess H P ∧
      (∀ t : ℝ≥0, AEMeasurable (H t) P) ∧
      (∀ᵐ ω ∂P, Monotone (fun t : ℝ≥0 => H t ω)) ∧
      (∀ t : ℝ≥0, ∀ᵐ ω ∂P, ∃ s : ℝ≥0, H t ω = B1.pathSupAt X ((s : WithTop ℝ≥0)) ω) ∧
      (∀ (t : ℝ≥0) (θ : ℝ), 0 ≤ θ →
        (∫ ω, Real.exp (-θ * H t ω) ∂P) = Real.exp (-(t : ℝ) * κ 0 θ)) ∧
      (∀ θ : ℝ, 0 ≤ θ → 0 < κ q θ) ∧
      0 ≤ a0 ∧ 0 ≤ d0 ∧ νH (Set.Iic 0) = 0 ∧
      IntegrableOn (fun x : ℝ => min x 1) (Set.Ioi (0 : ℝ)) νH ∧
      (∀ θ : ℝ, 0 ≤ θ → κ q θ = a0 + d0 * θ +
        ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-θ * x)) ∂νH))
    (hSup : ∀ θ : ℝ, 0 ≤ θ →
      (∫ pair, Real.exp (-θ * B1.expMaximum X e pair) ∂(P.prod ν)) = κ q 0 / κ q θ),
    ∃ a : ℝ, ∃ rho0 : Measure ℝ, 0 ≤ a ∧ a ≤ 1 ∧
      rho0 (Set.Ici 0) ≤ 1 ∧ rho0 (Set.Iic 0) = 0 ∧
      (∀ θ : ℝ, 0 ≤ θ → (∫ pair, Real.exp (-θ * B1.expMaximum X e pair) ∂(P.prod ν)) =
        a + ∫ t in Set.Ioi (0 : ℝ), (1 + θ * t)⁻¹ ∂rho0) ∧
      (∀ y : ℝ, 0 < y → ((P.prod ν) {pair : Ω × E | y < B1.expMaximum X e pair}).toReal =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-y / t) ∂rho0) := by
  sorry

end Kyprianou.Ch09
