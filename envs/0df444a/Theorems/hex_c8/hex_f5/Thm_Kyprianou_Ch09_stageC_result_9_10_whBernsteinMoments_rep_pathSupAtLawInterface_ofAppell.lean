-- Prove2me | Theorems.hex_c8.hex_f5.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_pathSupAtLawInterface_ofAppell
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_pathSupAtLawInterface_ofAppell
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-03T02:20:03.993522+00:00
-- url     : https://prove2.me/theorems/c8f539cf-af56-5af1-9b43-be1884a83731
-- title:
--   Result 9.10, Wiener-Hopf build N0': law interface for the maximum, via the Appell family
-- statement:
--   Corrected variant of node N0 of the Wiener\u2013Hopf build behind Theorem 9.10 of Kyprianou (2006), Chapter 9. The original N0 statement assumed only the source model, and that is too weak: the horizon function $e$ in the Chapter 9 context carries no measurability hypothesis, and for a non-measurable horizon the pathwise supremum $Y = \bar X_{e_q}$ need not be a.e. measurable (take a two-point horizon space with the indiscrete $\sigma$-algebra and $e$ selecting between the horizons $0$ and $1$; then $Y$ depends nontrivially on the horizon coordinate, which no measurable function on the product can reproduce a.e.). In the full context of the representation statement, measurability is instead a posteriori: the Appell clause at $k = 1$ makes $Q_1(Y) = Y + c$ integrable, hence a.e. strongly measurable, and therefore $Y$ itself is a.e. measurable. The remaining clauses are pathwise: the time set defining $Y$ always contains $0$ and $X_0 = 0$, so $Y \ge 0$ everywhere (with the real supremum convention covering the unbounded case), and the pushforward law is a probability measure supported on $[0, \infty)$.
-- source:
--   Kyprianou (2006), Chapter 9, Theorem 9.10 context; corrected node N0' of the WORMHOLE/MDL v1.1 decomposition of stageC_result_9_10_whBernsteinMoments_rep, 2026-12-03 (supersedes the SourceModel-only N0, which is false as stated).

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_pathSupAtLawInterface_ofAppell :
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
    AEMeasurable (B1.expMaximum X e) (P.prod ν) ∧
    (∀ᵐ pair ∂(P.prod ν), 0 ≤ B1.expMaximum X e pair) ∧
    IsProbabilityMeasure ((P.prod ν).map (B1.expMaximum X e)) ∧
    (P.prod ν).map (B1.expMaximum X e) (Set.Iio 0) = 0 := by
  sorry

end Kyprianou.Ch09
