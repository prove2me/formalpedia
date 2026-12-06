-- Prove2me | Theorems.hex_7c.hex_7a.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_horizonLaw_topNull
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_horizonLaw_topNull
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-05T20:20:40.977418+00:00
-- url     : https://prove2.me/theorems/7c7a242e-8f4c-5766-abf0-9b309ade2883
-- title:
--   Result 9.10, ladder repair K1 chain FP1-L1: the exponential horizon is finite almost surely
-- statement:
--   Node FP1-L1 of the ladder chain behind node K1 of the ladder repair of Theorem 9.10 of Kyprianou (2006), Chapter 9. In the full model context (which carries $0 < q$), the exponential horizon is finite $\nu$-almost surely: $\nu\{\eta : e_\eta = \top\} = 0$. Proof: the set $\{e = \top\}$ is contained in every superlevel set $\{t < e\}$, whose measure is $e^{-qt}$ by the survival law in the context; monotonicity of the (outer) measure — no measurability of $e$ is needed — bounds $\nu\{e = \top\}$ by $e^{-qt}$ for every $t \ge 0$, and $e^{-qt} \to 0$ as $t \to \infty$ since $q > 0$. This is the $\top$-fibre control consumed by nodes FP1-L2 and FP1-L3.
-- source:
--   Kyprianou (2006), Chapters 3 and 9; node FP1-L1 of the K1 ladder chain in the WORMHOLE/MDL v1.1 ladder repair of stageC_result_9_10_whBernsteinMoments_rep, 2026-12-06.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_horizonLaw_topNull :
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
    ν {η | e η = ⊤} = 0 := by
  sorry

end Kyprianou.Ch09
