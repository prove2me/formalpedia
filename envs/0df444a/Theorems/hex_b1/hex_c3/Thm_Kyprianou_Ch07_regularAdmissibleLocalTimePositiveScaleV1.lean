-- Prove2me | Theorems.hex_b1.hex_c3.Thm_Kyprianou_Ch07_regularAdmissibleLocalTimePositiveScaleV1
-- name    : Kyprianou.Ch07.regularAdmissibleLocalTimePositiveScaleV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T16:04:06.488631+00:00
-- url     : https://prove2.me/theorems/b1c36d51-77a9-5a5c-9a4b-b1b98e785328
-- title:
--   Positive scaling of a regular admissible local time
-- statement:
--   At a regular maximum, multiplying an admissible local-time clock by any strictly positive scalar preserves admissibility, including its Stieltjes support and stopping-time regeneration law.

import Mathlib
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.regularAdmissibleLocalTimePositiveScaleV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : NNReal → MeasurableSpace Ω)
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hR : IsRegularFor P X 0 (Ici 0))
    (c : NNReal) (hc : 0 < c) :
    IsAdmissibleLocalTimeAtMaximum P F X (fun t w => c * L t w) := by sorry
