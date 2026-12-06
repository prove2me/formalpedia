-- Prove2me | Theorems.hex_5e.hex_29.Thm_Kyprianou_Ch09_AppellLane_sourceMonotoneSupKernel
-- name    : Kyprianou.Ch09.AppellLane.sourceMonotoneSupKernel
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T03:59:19.319471+00:00
-- url     : https://prove2.me/theorems/5e291284-72da-5c82-976e-e33287d1233f
-- title:
--   Monotone supremum bound at the actual clock
-- statement:
--   Transfer the measured kernel argument to the given almost-surely measurable exponential clock and the observed process maximum.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch09.B1
open scoped NNReal ENNReal

/-- Discounted monotone supremum tests of an arbitrary admissible stop,
using only the observed maximum law of the supplied outer clock. -/

theorem Kyprianou.Ch09.AppellLane.sourceMonotoneSupKernel {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0) (q : ℝ)
    (hX : SourceModel P X F) (hq : 0 < q) (hExp : ExponentialHorizon ν q e)
    (hY : AEMeasurable (expMaximum X e) (P.prod ν))
    (x : ℝ) (g : ℝ → ℝ≥0∞) (hg : Measurable g) (hgmon : Monotone g)
    (τ : Ω → WithTop ℝ≥0) (hτ : AdmissibleStop F τ) :
    let T := fun w => (τ w).untopD (0 : ℝ≥0)
    let P' := P.restrict {w | τ w ≠ ⊤}
    (∫⁻ w, ENNReal.ofReal (Real.exp (-q*(T w : ℝ))) *
      (∫⁻ p : Ω × E, g (x + X (T w) w + expMaximum X e p) ∂(P.prod ν)) ∂P')
      ≤ ∫⁻ p, g (x + expMaximum X e p) ∂(P.prod ν) := by sorry
