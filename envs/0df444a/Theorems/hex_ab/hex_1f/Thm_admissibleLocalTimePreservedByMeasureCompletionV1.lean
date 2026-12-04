-- Prove2me | Theorems.hex_ab.hex_1f.Thm_admissibleLocalTimePreservedByMeasureCompletionV1
-- name    : admissibleLocalTimePreservedByMeasureCompletionV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:36:18.689265+00:00
-- url     : https://prove2.me/theorems/ab1f487e-3fab-522d-a21b-9b9460e70ab6
-- title:
--   Completion preserves the supplied admissible maximum clock
-- statement:
--   Completing the ambient probability space preserves an admissible maximum local time in its original filtration, including both the regeneration law and the regular and marked clock alternatives.
-- source:
--   Kyprianou Chapter 7, Theorem 7.7, clock completion

import Mathlib
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter Set ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem admissibleLocalTimePreservedByMeasureCompletionV1
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (h : IsAdmissibleLocalTimeAtMaximum P F X L) :
    IsAdmissibleLocalTimeAtMaximum P.completion
      (fun t => (show MeasurableSpace (NullMeasurableSpace Omega P) from F t))
      (fun t (w : NullMeasurableSpace Omega P) => X t w)
      (fun t (w : NullMeasurableSpace Omega P) => L t w) := by sorry
