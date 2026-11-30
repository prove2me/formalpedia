-- Prove2me | Theorems.hex_6a.hex_3a.Thm_Kyprianou_Ch06_randomPositiveTimeMaximumMeasurable
-- name    : Kyprianou.Ch06.randomPositiveTimeMaximumMeasurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T23:38:55.114812+00:00
-- url     : https://prove2.me/theorems/6a3a66e3-af76-5d2d-b632-6cabe1f8da27
-- title:
--   Running maximum at a positive measurable time and positive Laplace denominator
-- statement:
--   Running maximum at a positive measurable time and positive Laplace denominator
-- source:
--   Kyprianou (2006), Exercise 6.7(i), p.176 and solution pp.332–333.

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem randomPositiveTimeMaximumMeasurable {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : NNReal → Ω → ℝ)
    (hX : IsRealLevyProcess P X) (e : Ω → NNReal)
    (he : Measurable e) (hepos : ∀ᵐ w ∂P, 0 < e w) :
    AEMeasurable (fun w => runningMaximum X (e w) w) P ∧
      ∀ β : ℝ, 0 ≤ β → 0 < ∫ w, Real.exp (-β * runningMaximum X (e w) w) ∂P := by
  sorry
end Kyprianou.Ch06
