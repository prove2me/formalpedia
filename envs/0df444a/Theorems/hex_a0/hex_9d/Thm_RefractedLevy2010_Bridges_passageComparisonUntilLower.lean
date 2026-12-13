-- Prove2me | Theorems.hex_a0.hex_9d.Thm_RefractedLevy2010_Bridges_passageComparisonUntilLower
-- name    : RefractedLevy2010.Bridges.passageComparisonUntilLower
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:22:38.714502+00:00
-- url     : https://prove2.me/theorems/a09dcee2-25f0-5cc9-a4d0-424f2fcd8a9c
-- title:
--   Matching lower clocks and successful upper exits for paths that agree up to the lower clock
-- statement:
--   A global path inequality and agreement up to the first lower exit force both lower clocks to agree and identify successful upper exits.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.passageComparisonUntilLower {Ω : Type*} (U V : ℝ≥0 → Ω → ℝ) (ω : Ω) (a b : ℝ)
    (hUV : ∀ t, V t ω ≤ U t ω)
    (hagree : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ lower U b ω → U t ω = V t ω) :
    lower U b ω = lower V b ω ∧
      (upper U a ω < lower U b ω ↔ upper V a ω < lower V b ω) ∧
      (upper U a ω < lower U b ω → upper U a ω = upper V a ω)  := by sorry
