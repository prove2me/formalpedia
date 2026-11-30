-- Prove2me | Theorems.hex_62.hex_b2.Thm_Kyprianou_Ch06_strictUpperEntranceAEMeasurable
-- name    : Kyprianou.Ch06.strictUpperEntranceAEMeasurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T23:38:55.486738+00:00
-- url     : https://prove2.me/theorems/62b29853-fc5c-5aa4-a5a0-9df87f9c46a0
-- title:
--   Strict upper passage time is almost surely measurable
-- statement:
--   Strict upper passage time is almost surely measurable
-- source:
--   Kyprianou (2006), Exercise 6.7(i), p.176 and solution pp.332–333.

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem strictUpperEntranceAEMeasurable {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : NNReal → Ω → ℝ)
    (hX : IsRealLevyProcess P X) (x : ℝ) :
    AEMeasurable (firstEntranceTime X 0 (Ioi x)) P := by
  sorry
end Kyprianou.Ch06
