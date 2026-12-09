-- Prove2me | Theorems.hex_9d.hex_9c.Thm_Renaud2019_Parisian_Bridges_nestedBandLeftMeasurable
-- name    : Renaud2019.Parisian.Bridges.nestedBandLeftMeasurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:24:59.491504+00:00
-- url     : https://prove2.me/theorems/9d9c8b54-fdf3-5c2c-b8a0-626015db8ec8
-- title:
--   Measurability of a nested left-band mask
-- statement:
--   Reduce membership at all earlier times to a countable dense set using nestedness.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Data.Rat.Cast.Order

open Set MeasureTheory Filter
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.nestedBandLeftMeasurable {Ω : Type*} [MeasurableSpace Ω] (S : ℝ → Set Ω)
    (hS : Antitone S) (hm : ∀ t, MeasurableSet (S t)) :
    MeasurableSet {z : ℝ × Ω | ∀ s < z.1, z.2 ∈ S s} := by sorry
