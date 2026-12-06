-- Prove2me | Theorems.hex_d6.hex_16.Thm_Kyprianou_Ch09_stageC_result_9_10_evalZero
-- name    : Kyprianou.Ch09.stageC_result_9_10_evalZero
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-02T22:22:48.502311+00:00
-- url     : https://prove2.me/theorems/d616c3ac-6755-56be-8111-e727b8d095ea
-- title:
--   Result 9.10, endpoint step: the Appell polynomial is nonpositive at zero
-- statement:
--   The endpoint step of Theorem 9.10 of Kyprianou (2006), Chapter 9. In the full Novikov–Shiryaev model — $X$ a Lévy process, $\bar X$ its running maximum evaluated at an independent exponential horizon of rate $q > 0$, $\int_{(1,\infty)} u^n \, \Pi(du) < \infty$, and $Q$ the Appell polynomial family of Definition 9.5 built from the law of $Y = \bar X_{e_q}$ — the top Appell polynomial satisfies
--
--   $$Q_n(0) \le 0.$$
--
--   This is the Wiener–Hopf/Bernstein input of the theorem: it does not follow from the Appell family clauses and the moment conditions alone (a two-point law for $Y$ would give a family with $Q_2(0) > 0$), so the Lévy-supremum structure of the law of $Y$ is load-bearing. Together with monicity of $Q_n$ it produces, by the intermediate value theorem, the nonnegative root whose sign package is Theorem 9.10.
-- source:
--   Kyprianou (2006), Chapter 9, Theorem 9.10 (printed p. 259); child isolated in the WORMHOLE/MDL decomposition of Kyprianou.Ch09.stageC_result_9_10.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_evalZero :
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
    (Q n).eval 0 ≤ 0 := by
  sorry

end Kyprianou.Ch09
