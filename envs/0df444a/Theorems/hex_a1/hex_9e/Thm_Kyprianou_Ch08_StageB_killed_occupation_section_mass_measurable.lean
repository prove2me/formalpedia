-- Prove2me | Theorems.hex_a1.hex_9e.Thm_Kyprianou_Ch08_StageB_killed_occupation_section_mass_measurable
-- name    : Kyprianou.Ch08.StageB.killed_occupation_section_mass_measurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:57:47.962797+00:00
-- url     : https://prove2.me/theorems/a19e30b7-bc57-5568-845d-8efc31f417cd
-- title:
--   Time measurability of a killed occupation section mass
-- statement:
--   With jointly measurable reserves and a measurable killing clock, the mass of the killed event occupying the upper half-line is measurable as a function of time.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Theorem 8.12 (zero-discount supporting result).

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.killed_occupation_section_mass_measurable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (V : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (b : ℝ)
    (hV : Measurable (Function.uncurry V)) (hτ : Measurable τ) :
    Measurable (fun t : ℝ≥0 => P {w | (t : WithTop ℝ≥0) < τ w ∧ b ≤ V t w}) := by sorry
