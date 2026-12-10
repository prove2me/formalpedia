-- Prove2me | Theorems.hex_72.hex_aa.Thm_Mata2024_Bridges_positiveTimeTranslation
-- name    : Mata2024.Bridges.positiveTimeTranslation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:14:42.926096+00:00
-- url     : https://prove2.me/theorems/72aa47a0-8394-5546-a3f0-f9b1c2015f20
-- title:
--   Positive Time Translation
-- statement:
--   Positive Time Translation. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.positiveTimeTranslation (q : ℝ) :
    (volume.restrict (Ioi (0:ℝ))).map (fun t : ℝ => q+t) = volume.restrict (Ioi q) := by sorry
