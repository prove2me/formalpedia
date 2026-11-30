-- Prove2me | Theorems.hex_ae.hex_5d.Thm_Kyprianou_Ch06_actualInverseClockKilledTimeRectangleLaw
-- name    : Kyprianou.Ch06.actualInverseClockKilledTimeRectangleLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:24:06.482171+00:00
-- url     : https://prove2.me/theorems/ae5d442a-3eba-58bd-b047-2c56dfb48fb5
-- title:
--   Killed ladder time increment and stopped height rectangle factorisation
-- statement:
--   For an admissible maximum local time, the surviving inverse time increment at a later level factorises from the inverse time and maximum at the earlier level, with the killed fresh increment marginal.
-- source:
--   Kyprianou (2006), Chapter 6 killed ladder regeneration.

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem actualInverseClockKilledTimeRectangleLaw
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (L : NNReal → Omega → NNReal) (F : NNReal → MeasurableSpace Omega)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L) :
    ∀ (s t : NNReal) (A : Set (NNReal × ℝ)) (B : Set NNReal),
      MeasurableSet A → MeasurableSet B →
      P {w | inverseLocalTime L (s+t) w ≠ ⊤ ∧
        (((inverseLocalTime L s w).untopD 0,
          runningMaximum X ((inverseLocalTime L s w).untopD 0) w) ∈ A ∧
        (inverseLocalTime L (s+t) w).untopD 0 -
          (inverseLocalTime L s w).untopD 0 ∈ B)} =
      P {w | inverseLocalTime L s w ≠ ⊤ ∧
        ((inverseLocalTime L s w).untopD 0,
          runningMaximum X ((inverseLocalTime L s w).untopD 0) w) ∈ A} *
      P {w | inverseLocalTime L t w ≠ ⊤ ∧
        (inverseLocalTime L t w).untopD 0 ∈ B} := by
  sorry
end Kyprianou.Ch06
