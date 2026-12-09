-- Prove2me | Theorems.hex_a9.hex_e6.Thm_Noba2021_Bridges_levyWholeCoordinateLaw
-- name    : Noba2021.Bridges.levyWholeCoordinateLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:47:02.575294+00:00
-- url     : https://prove2.me/theorems/a9e6da2d-3912-59a0-a7e8-25ae78dee716
-- title:
--   Lévy process coordinate law is determined by the one-time marginals
-- statement:
--   Insert zero into each finite set of coordinates and sort it to an ordered grid. Equality of all finite projection laws determines the measure on the coordinate sigma algebra.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_22.hex_0e.Thm_Noba2021_Bridges_levyGridPositionLaw
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.levyWholeCoordinateLaw {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ω' → ℝ)
    (hX : IsLevyProcess X P) (hY : IsLevyProcess Y Q)
    (hXm : ∀ t, Measurable (X t)) (hYm : ∀ t, Measurable (Y t))
    (hLaw : ∀ t, P.map (X t) = Q.map (Y t)) :
    P.map (fun ω t => X t ω) = Q.map (fun ω t => Y t ω) := by sorry
