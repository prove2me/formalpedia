-- Prove2me | Theorems.hex_cc.hex_01.Thm_Kyprianou_Ch07_Bridges_negativeDriftImpliesFiniteSignIntegral
-- name    : Kyprianou.Ch07.Bridges.negativeDriftImpliesFiniteSignIntegral
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:03:06.0302+00:00
-- url     : https://prove2.me/theorems/cc0143bf-3418-5294-a5e3-990e27703873
-- title:
--   Negative drift implies finite nonnegative-sign integral
-- statement:
--   Almost-sure negative drift implies positive probability of staying below -1 after some fixed integer time. For every mesh with spacing above that time, the walk stays strictly negative with at least that probability. The harmonic-series persistence theorem therefore bounds all corresponding harmonic sums by the same finite logarithmic constant. The large-time mesh averaging theorem gives finiteness of the continuous reciprocal-time sign integral.
-- source:
--   Kyprianou (2006), Theorem 7.1; converse needed for oscillation.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_a9.hex_ac.Def_Kyprianou_Ch07_DriftOscillationObservables
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.negativeDriftImpliesFiniteSignIntegral {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hDrift : Kyprianou.Ch07.DriftsToNegInfinity P X) :
    Kyprianou.Ch07.nonnegativeSignIntegral P X<⊤ := by
  sorry
