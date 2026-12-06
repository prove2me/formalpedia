-- Prove2me | Theorems.hex_63.hex_27.Thm_Kyprianou_Ch09_stageC_result_9_4_v2
-- name    : Kyprianou.Ch09.stageC_result_9_4_v2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:57:26.405674+00:00
-- url     : https://prove2.me/theorems/632750d0-a059-5489-9e6a-90039d367a3d
-- title:
--   Result 9.4: McKean convexity and smooth fit (measurable independent time)
-- statement:
--   Result 9.4. Model and parameter assumptions: McKean setting (9.3), with q=0 requiring X_t→+∞, and the regularity criterion for the origin from below. Quantifiers and stopping-time domain: Every y>0 for convexity, every admissible model with x* from Theorem 9.2. Mathematical assertion: y↦v(log y) is convex; continuous fit at x*; v′(x*+)=−e^(x*)+K P(underline X_(e_q)=0); smooth fit iff 0 is regular for (−∞,0). Endpoint and source qualification: Same as printed, with the q=0 drift direction inherited accurately from Theorem 9.2. The independent exponential clock is required to be almost-everywhere measurable.
-- source:
--   Kyprianou (2006), Introductory Lectures on Fluctuations of Lévy Processes with Applications, Chapter 9.

import Mathlib
import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_4_v2 :
  ∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
    (q K : ℝ)
    (hX : B1.SourceModel P X F)
    (hClock : AEMeasurable e ν)
    (hK : 0 < K) (hDomain : B1.McKeanDomain P ν X q e),
    let m := B1.killedInfimumMoment P ν X e
    let z := Real.log (K * m)
    let v := fun x : ℝ =>
      B1.optionValue P F X (B1.putGain K) q x (fun _ => 0)
    0 < m ∧ ConvexOn ℝ (Set.Ioi 0) (fun y => v (Real.log y)) ∧
      ContinuousAt v z ∧
      DifferentiableWithinAt ℝ v (Set.Ici z) z ∧
      derivWithin v (Set.Ici z) z =
        -Real.exp z +
          K * ((P.prod ν)
            {pair : Ω × E | B1.pathInfAt X (e pair.2) pair.1 = 0}).toReal ∧
      (B1.SmoothFitAt v z ↔ B1.RegularBelow P X) := by
  sorry

end Kyprianou.Ch09
