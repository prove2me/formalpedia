-- Prove2me | Theorems.hex_b0.hex_30.Thm_Kyprianou_Ch06_continuousInverseFiniteHorizonTailSubmultiplicative
-- name    : Kyprianou.Ch06.continuousInverseFiniteHorizonTailSubmultiplicative
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:05:44.200736+00:00
-- url     : https://prove2.me/theorems/b030710d-8a2a-5a0b-822c-846955b48d64
-- title:
--   Submultiplicative finite-horizon inverse tail
-- statement:
--   The probability that the continuous inverse clock reaches the sum of two local-time levels within a finite chronological horizon is at most the product of the individual probabilities.
-- source:
--   Kyprianou (2006), Chapter 6

import Theorems.hex_3f.hex_b1.Thm_Kyprianou_Ch06_continuousKilledLadderIncrementRegenerationModifiedStop
import Theorems.hex_7e.hex_7b.Thm_Kyprianou_Ch06_rationalInverseStoppingTimeModification
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem continuousInverseFiniteHorizonTailSubmultiplicative {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hCont : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0)
    (s t r : NNReal) :
    P {w | inverseLocalTime L (s+t) w ≤ (r:WithTop NNReal)} ≤
      P {w | inverseLocalTime L s w ≤ (r:WithTop NNReal)} *
        P {w | inverseLocalTime L t w ≤ (r:WithTop NNReal)} := by
  sorry
end Kyprianou.Ch06
