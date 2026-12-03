-- Prove2me | Theorems.hex_6a.hex_1f.Thm_Kyprianou_Ch09_stageC_result_9_10_interlace_ofBernstein
-- name    : Kyprianou.Ch09.stageC_result_9_10_interlace_ofBernstein
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-03T02:09:26.248119+00:00
-- url     : https://prove2.me/theorems/6a1f0a78-4547-5032-ac85-4360bb442fd9
-- title:
--   Result 9.10, interlacing step under a Bernstein moment law: positivity of Q_n forces positivity of Q_{n-1}
-- statement:
--   The interlacing step of Theorem 9.10 of Kyprianou (2006), Chapter 9, in the full Novikov–Shiryaev model, with the Wiener–Hopf / Bernstein moment structure of the supremum law made explicit as a hypothesis. Let $Q$ be the Appell polynomial family of the exponential-horizon supremum $Y = \bar X_{e_q}$ (the `expMaximum` of the model), with $n \ge 1$. Assume in addition that the moments of $Y$ admit a Bernstein representation: there is a measure $\rho$ on $[0, \infty)$ of total mass at most $1$ such that for every $1 \le j \le n$, $\mathbb{E}[Y^j] = j! \int_0^\infty t^j \, d\rho(t)$, with the stated integrability side conditions. Then the Appell polynomials interlace on the positive half-line in the following sense: at every $t \ge 0$, positivity of $Q_n$ forces positivity of $Q_{n-1}$, i.e. $Q_n(t) > 0 \Rightarrow Q_{n-1}(t) > 0$. This is the Bernstein-carrying variant of `stageC_result_9_10_interlace`: the same statement without the Bernstein hypothesis is the interlacing child of the no-return step of Result 9.10, where the representing measure $\rho$ is instead supplied by the Wiener–Hopf factorisation of the supremum law.
-- source:
--   Kyprianou (2006), Chapter 9, Theorem 9.10 (printed pp. 261-263). Bernstein-carrying variant of the interlacing child stageC_result_9_10_interlace in the WORMHOLE/MDL v1.1 decomposition of Kyprianou.Ch09.stageC_result_9_10_noReturn; the added moment hypothesis is the one consumed by stageC_result_9_10_appellEvalZeroOfBernstein.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_interlace_ofBernstein :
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
    (hBern : ∃ ρ : Measure ℝ, ρ (Set.Ici 0) ≤ 1 ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ n →
        IntegrableOn (fun t : ℝ => t ^ j) (Set.Ici 0) ρ) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ n →
        Integrable (fun ω => ((B1.expMaximum X e) ω) ^ j) (P.prod ν)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ n →
        (∫ ω, ((B1.expMaximum X e) ω) ^ j ∂(P.prod ν)) =
          (Nat.factorial j : ℝ) * ∫ t in Set.Ici (0 : ℝ), t ^ j ∂ρ)),
    ∀ t : ℝ, 0 ≤ t → 0 < (Q n).eval t →
      0 < (Q (n - 1)).eval t := by
  sorry

end Kyprianou.Ch09
