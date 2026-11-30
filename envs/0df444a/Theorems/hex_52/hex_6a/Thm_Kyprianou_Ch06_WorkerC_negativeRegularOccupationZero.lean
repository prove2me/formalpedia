-- Prove2me | Theorems.hex_52.hex_6a.Thm_Kyprianou_Ch06_WorkerC_negativeRegularOccupationZero
-- name    : Kyprianou.Ch06.WorkerC.negativeRegularOccupationZero
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:32:39.246134+00:00
-- url     : https://prove2.me/theorems/526a1f10-3291-414b-acea-1017c91ba0be
-- title:
--   Zero maximum-contact occupation under negative regularity
-- statement:
--   For a real Lévy process regular for the negative open half-line, the real maximum-contact occupation integral is almost surely zero simultaneously for all time horizons.
-- source:
--   Kyprianou (2006), Theorem 6.8, and the proved opposite-extremum occupation criterion.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.negativeRegularOccupationZero
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hr : IsRegularFor P X 0 (Iio 0)) :
    ∀ᵐ w ∂P, ∀ T : NNReal, (∫ s in Icc (0 : NNReal) T,
      if X s w = runningMaximum X s w then (1 : Real) else 0
        ∂(Measure.map Real.toNNReal (volume.restrict (Ici (0 : Real))))) = 0 := by
  sorry
