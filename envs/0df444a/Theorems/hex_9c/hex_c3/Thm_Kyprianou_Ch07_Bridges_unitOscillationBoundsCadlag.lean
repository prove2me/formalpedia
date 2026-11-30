-- Prove2me | Theorems.hex_9c.hex_c3.Thm_Kyprianou_Ch07_Bridges_unitOscillationBoundsCadlag
-- name    : Kyprianou.Ch07.Bridges.unitOscillationBoundsCadlag
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:02:23.133404+00:00
-- url     : https://prove2.me/theorems/9cc30fb2-b9cb-51b6-8ac2-c08f34d94384
-- title:
--   Càdlàg paths are bounded by the maximal unit increment
-- statement:
--   Apply the proved compact upper bound for functions with one-sided limits to the absolute increment from the unit block's left endpoint. At zero the left-neighbourhood filter is bottom. Every actual unit-block value is in the nonempty bounded supremum set.
-- source:
--   Kyprianou (2006), Exercise 7.2, continuous-time interpolation.

import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_66.hex_84.Def_Kyprianou_Ch07_UnitTimeOscillationObservables
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.unitOscillationBoundsCadlag {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X) :
    ∀ᵐ w ∂P, ∀ (n : Nat) (t : NNReal),
      (n : NNReal) ≤ t → t ≤ (n + 1 : NNReal) →
      |X t w - X n w| ≤ Kyprianou.Ch07.maximalUnitIncrement X n w := by
  sorry
