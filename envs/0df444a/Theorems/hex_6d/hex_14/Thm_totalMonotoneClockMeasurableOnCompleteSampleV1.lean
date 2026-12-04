-- Prove2me | Theorems.hex_6d.hex_14.Thm_totalMonotoneClockMeasurableOnCompleteSampleV1
-- name    : totalMonotoneClockMeasurableOnCompleteSampleV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T21:59:50.78034+00:00
-- url     : https://prove2.me/theorems/6d14a0d0-d99a-564b-b54d-733b72f367b9
-- title:
--   Actual total monotone clock is measurable on a complete sample space
-- statement:
--   An almost surely monotone nonnegative clock with measurable deterministic samples has measurable total clock on a complete sample space.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set Filter MeasureTheory
open scoped ENNReal NNReal
set_option autoImplicit false

theorem totalMonotoneClockMeasurableOnCompleteSampleV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [P.IsComplete]
    (L : NNReal → Ω → NNReal)
    (hL : ∀ t, Measurable (L t))
    (hM : ∀ᵐ w ∂P, Monotone (fun t => L t w)) :
    Measurable (fun w => sSup ((fun t : NNReal => (L t w:WithTop NNReal)) '' univ)) := by sorry
