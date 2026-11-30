-- Prove2me | Theorems.hex_54.hex_62.Thm_Kyprianou_Ch07_Bridges_countableVariableEndpointCrossingBound
-- name    : Kyprianou.Ch07.Bridges.countableVariableEndpointCrossingBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:53:31.033134+00:00
-- url     : https://prove2.me/theorems/54623cb5-cd88-5252-8354-0bdd8115ec4e
-- title:
--   Countable-grid crossing bound with prescribed later endpoints
-- statement:
--   Use a common measurable Lévy-process version. Apply the finite variable-endpoint crossing inequality to successive finite prefixes of the sample set, then bound its endpoint event by the countable endpoint event. Continuity of probability from below and common almost-sure path equality give the result.
-- source:
--   Kyprianou (2006), Theorem 7.1; continuous-time interpolation.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Measure.MeasureSpace
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.countableVariableEndpointCrossingBound {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (a b : Real) (samples : Nat → NNReal) (v : NNReal → NNReal)
    (hv : ∀ t, t ≤ v t)
    (hGood : ∀ t, (1/2 : ENNReal) ≤ P {w | |X (v t) w-X t w| ≤ a}) :
    P {w | ∃ i : Nat, b+a < X (samples i) w} * (1/2 : ENNReal) ≤
      P {w | ∃ i : Nat, b < X (v (samples i)) w} := by
  sorry
