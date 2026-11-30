-- Prove2me | Theorems.hex_c7.hex_13.Thm_Kyprianou_Ch06_WorkerA_openRegularityZeroOppositeExtremumOccupation
-- name    : Kyprianou.Ch06.WorkerA.openRegularityZeroOppositeExtremumOccupation
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T22:55:50.818577+00:00
-- url     : https://prove2.me/theorems/c7137fc5-b212-5eeb-9b92-a3d90c8a32af
-- title:
--   Regular entrance eliminates opposite-extremum occupation
-- statement:
--   If the positive open half-line is regular then the process spends zero Lebesgue time at its running minimum almost surely; the reflected statement holds for regular negative entrance and the maximum.
-- source:
--   Kyprianou (2006), Exercise 6.4 and solution, pp. 175, 331.

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.openRegularityZeroOppositeExtremumOccupation
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X) :
    (Kyprianou.Ch06.IsRegularFor P X 0 (Set.Ioi 0) →
      ∀ᵐ omega ∂P, (∫⁻ t : NNReal, if X t omega = sInf ((fun u : NNReal => X u omega) '' Set.Icc 0 t) then (1 : ENNReal) else 0 ∂(Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real))))) = 0) ∧
    (Kyprianou.Ch06.IsRegularFor P X 0 (Set.Iio 0) →
      ∀ᵐ omega ∂P, (∫⁻ t : NNReal, if X t omega = Kyprianou.Ch06.runningMaximum X t omega then (1 : ENNReal) else 0 ∂(Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real))))) = 0) := by
  sorry
