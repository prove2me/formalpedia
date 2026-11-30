-- Prove2me | Theorems.hex_bc.hex_63.Thm_Kyprianou_Ch06_WorkerC_continuousLadderSurvivalMultiplicative
-- name    : Kyprianou.Ch06.WorkerC.continuousLadderSurvivalMultiplicative
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:06:16.764171+00:00
-- url     : https://prove2.me/theorems/bc63c7cb-3ab8-58c8-a992-dc199b08f7a9
-- title:
--   Continuous ladder inverse survival multiplicativity
-- statement:
--   The continuous-clock inverse survival tail is multiplicative, including when the total local time is finite.
-- source:
--   Kyprianou (2006), Theorem 6.10, killed continuous ladder process.

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.continuousLadderSurvivalMultiplicative {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ t (A : Set Omega), P A = 0 → @MeasurableSet Omega (F t) A)
    (hCont : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0)
    (s t : NNReal) :
    P {w | inverseLocalTime L (s+t) w ≠ ⊤} =
      P {w | inverseLocalTime L s w ≠ ⊤} *
        P {w | inverseLocalTime L t w ≠ ⊤} := by
  sorry
