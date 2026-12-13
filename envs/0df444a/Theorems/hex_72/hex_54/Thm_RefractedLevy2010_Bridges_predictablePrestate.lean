-- Prove2me | Theorems.hex_72.hex_54.Thm_RefractedLevy2010_Bridges_predictablePrestate
-- name    : RefractedLevy2010.Bridges.predictablePrestate
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:45:05.303111+00:00
-- url     : https://prove2.me/theorems/725495a1-6d32-585d-9cde-3eed66c7156f
-- title:
--   Predictability of the genuine left-limit pre-jump value
-- statement:
--   Adapted regular paths have an adapted left-limit process. Its left continuity makes it predictable, including the prescribed initial value.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.predictablePrestate {Ω : Type*} [mΩ : MeasurableSpace Ω] (𝓕 : Filtration ℝ≥0 mΩ)
    (U : ℝ≥0 → Ω → ℝ) (hA : Adapted 𝓕 U) (hR : Regular U) :
    Measurable[𝓕.predictable] (fun p : ℝ≥0 × Ω => leftValue U p.1 p.2)  := by sorry
