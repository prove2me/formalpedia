-- Prove2me | Theorems.hex_79.hex_f9.Thm_Kyprianou_Ch08_StageB_time_minus_levy_clock_is_levy
-- name    : Kyprianou.Ch08.StageB.time_minus_levy_clock_is_levy
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:36:18.962136+00:00
-- url     : https://prove2.me/theorems/79f95cd6-5025-5ba9-a30a-d81b52c5ff0a
-- title:
--   Time minus a real Lévy clock is a Lévy process
-- statement:
--   Subtracting a real Lévy process from chronological time gives a real Lévy process.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal

/-- The time-minus-clock process is Lévy whenever the real clock is
Lévy. Each transformed increment is an affine map of one old increment. -/

theorem Kyprianou.Ch08.StageB.time_minus_levy_clock_is_levy {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P) :
    IsLevyProcess (fun t : ℝ≥0 => fun w => (t : ℝ) - X t w) P := by sorry
