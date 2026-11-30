-- Prove2me | Theorems.hex_b3.hex_3d.Thm_Kyprianou_Ch06_continuousAdmissibleClocksIndistinguishablyProportional
-- name    : Kyprianou.Ch06.continuousAdmissibleClocksIndistinguishablyProportional
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:31:15.630143+00:00
-- url     : https://prove2.me/theorems/b33d48c7-9ae0-53e1-a6ed-31754784cdce
-- title:
--   Continuous admissible maximum clocks are indistinguishably proportional
-- statement:
--   On a complete probability space, any two continuous admissible local times at the maximum of the same real Levy process are indistinguishably proportional with a strictly positive deterministic constant.
-- source:
--   Kyprianou (2006), Chapter 6 killed ladder regeneration.

import Theorems.hex_39.hex_50.Thm_Kyprianou_Ch06_continuousAdmissibleClockProportionalityAtHorizon
import Theorems.hex_e5.hex_19.Thm_Kyprianou_Ch06_continuousClockNaturalFiltrationAndPathFunctional
import Theorems.hex_15.hex_1f.Thm_Kyprianou_Ch06_WorkerC_delayedContactStopNatural
import Theorems.hex_15.hex_83.Thm_Kyprianou_Ch06_continuousClockFiniteHorizonGeometricTail
import Theorems.hex_15.hex_cd.Thm_Kyprianou_Ch06_integrableOfGeometricGridTail
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem continuousAdmissibleClocksIndistinguishablyProportional {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ) (L L' : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hL' : IsAdmissibleLocalTimeAtMaximum P F X L')
    (hc : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0)
    (hc' : ∀ᵐ w ∂P, Continuous (fun t => L' t w) ∧ L' 0 w = 0) :
    ∃ c : NNReal, 0 < c ∧ ∀ᵐ w ∂P, ∀ t, L' t w = c * L t w := by
  sorry
end Kyprianou.Ch06
