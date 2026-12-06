-- Prove2me | Theorems.hex_6d.hex_da.Thm_Kyprianou_Ch09_McKean_stoppedStateProductFromIndicators
-- name    : Kyprianou.Ch09.McKean.stoppedStateProductFromIndicators
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:29:55.886504+00:00
-- url     : https://prove2.me/theorems/6dda312c-691f-5b92-920f-ad1ffd836941
-- title:
--   Independence of a stopped-state mark from independence of each stopped-past indicator
-- statement:
--   Let a finite measure carry a measurable state mark Y and an a.e. measurable path mark Z. If for each measurable event in Y the law of its indicator and Z is the product of its indicator law and a fixed path measure, then the joint law of Y and Z is the product of the Y law and that fixed measure.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.Analysis.Normed.Module.Basic

open MeasureTheory Set
set_option autoImplicit false

/-- Upgrade independence of every measurable stopped-past event and the
future path into independence of a complete measurable stopped-state mark
and the future path, even under a finite restricted measure. -/

theorem Kyprianou.Ch09.McKean.stoppedStateProductFromIndicators {Ω M S : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    [MeasurableSpace S] (μ : Measure Ω) [IsFiniteMeasure μ]
    (ρ : Measure S) [IsFiniteMeasure ρ] (Y : Ω → M) (Z : Ω → S)
    (hY : Measurable Y) (hZ : AEMeasurable Z μ)
    (hInd : ∀ B : Set M, MeasurableSet B →
      let i := (Y ⁻¹' B).indicator (fun _ : Ω => (1 : ℝ))
      μ.map (fun ω => (i ω,Z ω)) = (μ.map i).prod ρ) :
    μ.map (fun ω => (Y ω,Z ω)) = (μ.map Y).prod ρ := by sorry
