-- Prove2me | Theorems.hex_94.hex_9f.Thm_Kyprianou_Ch05_extendedStopAddNNRealV1
-- name    : Kyprianou.Ch05.extendedStopAddNNRealV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T10:20:04.600375+00:00
-- url     : https://prove2.me/theorems/949fcd4c-d01d-51cc-92ae-bb41c6ba78a2
-- title:
--   Adding a nonnegative deterministic delay preserves extended stopping times
-- statement:
--   Adding a deterministic nonnegative delay to an extended nonnegative stopping time preserves the stopping-time property. Its finite sublevels are either empty or earlier sublevels of the original stopping time.
-- source:
--   Kyprianou (2006), Chapter 3

import Mathlib.Probability.Process.Stopping
import Mathlib.Data.ENNReal.Operations
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.extendedStopAddNNRealV1
    {Ω : Type} [MeasurableSpace Ω]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ) (a : ℝ≥0) :
    IsStoppingTime F (fun w => τ w + (a : WithTop ℝ≥0)) := by sorry
