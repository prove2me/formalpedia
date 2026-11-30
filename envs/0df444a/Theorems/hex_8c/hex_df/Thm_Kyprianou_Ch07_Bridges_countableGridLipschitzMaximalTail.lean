-- Prove2me | Theorems.hex_8c.hex_df.Thm_Kyprianou_Ch07_Bridges_countableGridLipschitzMaximalTail
-- name    : Kyprianou.Ch07.Bridges.countableGridLipschitzMaximalTail
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:44:19.119688+00:00
-- url     : https://prove2.me/theorems/8cdf30f3-21a4-541f-82a4-0e6e218b192f
-- title:
--   Countable-grid first-crossing maximal tail inequality
-- statement:
--   Replace the source process by its common-path measurable Lévy representative. Apply the finite-grid inequality to the increasing finite sets of sample times within the unit interval and pass to the countable union by continuity from below. The common path equality transfers both events and the residual bounds back to the original process.
-- source:
--   Kyprianou (2006), Exercise 7.2; maximal inequality and integrated tails.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.countableGridLipschitzMaximalTail {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (g : Real → Real) (hg : Measurable g) (hLip : ∀ x y : Real, g x ≤ g y + |y-x|)
    (samples : Nat → NNReal) (a : Real)
    (hGood : ∀ t : NNReal, t ≤ 1 →
      (1/2 : ENNReal) ≤ P {w | |X 1 w - X t w| ≤ a}) :
    P {w | ∃ i : Nat, samples i ≤ 1 ∧ 2*a < g (X (samples i) w)} *
      (1/2 : ENNReal) ≤ P {w | a < g (X 1 w)} := by
  sorry
