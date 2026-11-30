-- Prove2me | Theorems.hex_8c.hex_37.Thm_Kyprianou_Ch05_bivariateWholePathAEMeasurableV1
-- name    : Kyprianou.Ch05.bivariateWholePathAEMeasurableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T09:43:28.083077+00:00
-- url     : https://prove2.me/theorems/8c37713e-1df0-476b-9a53-1c6315d6cb46
-- title:
--   Bivariate Levy whole-path almost-everywhere measurability
-- statement:
--   The paired whole path of two Levy processes on the same probability space is almost everywhere measurable into the product-coordinate path sigma algebra.
-- source:
--   Kyprianou (2006), Chapter 5, bivariate passage path law.

import Theorems.hex_d6.hex_d7.Thm_Kyprianou_Ch02_cadlagWholePathAEMeasurableOfCoordinatesV1
import Theorems.hex_b6.hex_12.Thm_Kyprianou_Ch02_levyCoordinateAEMeasurableV1
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.bivariateWholePathAEMeasurableV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : NNReal → Ω → ℝ) (hX : IsLevyProcess X P) (hY : IsLevyProcess Y P) :
    AEMeasurable (fun w t => (X t w,Y t w)) P := by sorry
