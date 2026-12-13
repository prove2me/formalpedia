-- Prove2me | Theorems.hex_b5.hex_29.Thm_RefractedLevy2010_Bridges_rightContinuousProgressive
-- name    : RefractedLevy2010.Bridges.rightContinuousProgressive
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:10:15.268691+00:00
-- url     : https://prove2.me/theorems/b5290bb8-37a2-58b3-88e0-ee07b0a0f90e
-- title:
--   An adapted right-continuous real process is progressive
-- statement:
--   Cap time at the evaluation horizon to obtain joint measurability on each filtration slice.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.rightContinuousProgressive {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (𝓕 : Filtration ℝ≥0 mΩ) (U : ℝ≥0 → Ω → ℝ) (hU : Adapted 𝓕 U)
    (hR : ∀ ω t, ContinuousWithinAt (fun s => U s ω) (Ici t) t) :
    IsStronglyProgressive 𝓕 U  := by sorry
