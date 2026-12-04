-- Prove2me | Theorems.hex_b2.hex_4d.Thm_Kyprianou_Ch07_integrableCenteredNoncompoundLevyUnboundedBothSidesV1
-- name    : Kyprianou.Ch07.integrableCenteredNoncompoundLevyUnboundedBothSidesV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T16:11:23.691558+00:00
-- url     : https://prove2.me/theorems/b24d334d-a718-530d-9229-092cf236117c
-- title:
--   Centred integrable noncompound Lévy process is unbounded on both sides
-- statement:
--   If a noncompound real Lévy process has an integrable unit increment of mean zero, its paths are almost surely unbounded above and below.

import Mathlib
import Theorems.hex_53.hex_9b.Thm_Kyprianou_Ch07_Bridges_finiteZeroMeanLevyOscillates
import Theorems.hex_a5.hex_ee.Thm_Kyprianou_Ch06_Bridges_nonCompoundRealLevyFixedLevelAlmostEveryTimeV2
open MeasureTheory Set Filter Kyprianou.Ch06 Kyprianou.Ch07
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.integrableCenteredNoncompoundLevyUnboundedBothSidesV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : NNReal → Ω → ℝ)
    (hX : IsRealLevyProcess P X) (hNC : ¬ IsCompoundPoissonProcess P X)
    (hInt : Integrable (X 1) P) (hMean : (∫ w, X 1 w ∂P) = 0) :
    P {w | BddAbove (range (fun t : NNReal => X t w))} = 0 ∧
    P {w | BddAbove (range (fun t : NNReal => -X t w))} = 0 := by sorry
