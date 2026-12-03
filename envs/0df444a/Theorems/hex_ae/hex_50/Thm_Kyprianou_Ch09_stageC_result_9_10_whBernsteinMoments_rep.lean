-- Prove2me | Theorems.hex_ae.hex_50.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep
-- status  : Open
-- author  : @pageman
-- created : 2026-12-03T01:03:28.115765+00:00
-- url     : https://prove2.me/theorems/ae50d5c0-8e1f-53b6-a9c5-c018d59762a6
-- title:
--   Result 9.10, Wiener-Hopf step: Bernstein moment representation of the exponential-horizon maximum law
-- statement:
--   The law-level content of the Wiener–Hopf/Bernstein input to Theorem 9.10 of Kyprianou (2006), Chapter 9, isolated from all integrability bookkeeping. In the full model context (a Lévy process with Lévy–Khintchine triplet $(b, \sigma^2, \Pi)$, an independent exponential horizon of rate $q > 0$, the positive-jump moment condition, and an Appell polynomial family for $Y = \bar X_{e_q}$), there is a measure $\rho$ on $[0, \infty)$ of mass at most $1$ whose moments reproduce those of $Y$ with the exponential-mixture weights:
--
--   $$\mathbb{E}[Y^j] = j! \int_0^\infty t^j \, \rho(dt), \qquad 1 \le j \le n.$$
--
--   This is the moment shadow of the Wiener–Hopf factorisation: the density of $Y$ on $(0, \infty)$ is completely monotone, so $Y$ is a mixture of exponential laws with mean parameters distributed as $\rho$. It does not follow from moment data alone: a deterministic $Y \equiv 1$ would require $(\int t \, d\rho)^2 = 1 \le \rho([0,\infty)) \int t^2 d\rho \le 1/2$, so complete monotonicity of the supremum law is the load-bearing input. No Appell polynomial appears in the conclusion beyond the shared context.
-- source:
--   Kyprianou (2006), Chapter 9, Theorem 9.10 / Lemma 9.10 context (printed pp. 239-270); Wiener-Hopf factorisation for suprema at exponential times. Isolated as the law-level child of Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments in the WORMHOLE/MDL v1.1 (MT) decomposition, 2026-12-03.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep :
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
    ∃ ρ : Measure ℝ, ρ (Set.Ici 0) ≤ 1 ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ n →
        IntegrableOn (fun t : ℝ => t ^ j) (Set.Ici 0) ρ) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ n →
        (∫ pair, (B1.expMaximum X e pair) ^ j ∂(P.prod ν)) =
          (Nat.factorial j : ℝ) * ∫ t in Set.Ici (0 : ℝ), t ^ j ∂ρ) := by
  sorry

end Kyprianou.Ch09
