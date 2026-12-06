-- Prove2me | Theorems.hex_8d.hex_6e.Thm_Kyprianou_Ch09_AppellLane_unitSupMomentFromPositiveJumps
-- name    : Kyprianou.Ch09.AppellLane.unitSupMomentFromPositiveJumps
-- status  : Open
-- author  : @WillR
-- created : 2026-12-06T04:24:47.173926+00:00
-- url     : https://prove2.me/theorems/8d6e2afe-22f0-52a2-b4ea-8a039ef12fd7
-- title:
--   Unit-time maximum moment on the original source
-- statement:
--   Apply the proved Chapter 7 supremum moment criterion to the same Chapter 9 process and its positive jump moment.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal

theorem Kyprianou.Ch09.AppellLane.unitSupMomentFromPositiveJumps {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ)
    (levyMeasure : Measure ℝ) (n : ℕ) (hn : 0 < n)
    (hX : Kyprianou.Ch09.B1.SourceModel P X F)
    (hlevyMeasure : Kyprianou.Ch09.B1.IsJumpMeasureFor P X levyMeasure)
    (hm : Kyprianou.Ch09.B1.PositiveJumpMoment levyMeasure n) :
    Integrable (fun w => (Kyprianou.Ch09.B1.pathSupAt X (1 : WithTop ℝ≥0) w)^n) P := by sorry
