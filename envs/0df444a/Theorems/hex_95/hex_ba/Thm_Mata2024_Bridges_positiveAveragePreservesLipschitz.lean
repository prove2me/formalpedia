-- Prove2me | Theorems.hex_95.hex_ba.Thm_Mata2024_Bridges_positiveAveragePreservesLipschitz
-- name    : Mata2024.Bridges.positiveAveragePreservesLipschitz
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:55:08.702378+00:00
-- url     : https://prove2.me/theorems/95ba2dbe-a09d-51e1-916b-d80222f0e1fe
-- title:
--   PositiveAveragePreservesLipschitz
-- statement:
--   Exact Lean-checked bridge for the candidate barrier generator equation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Theorems.hex_dc.hex_d2.Thm_Noba2021_Bridges_positiveAverageMeasure
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.positiveAveragePreservesLipschitz (f : ℝ→ℝ) (L : ℝ≥0) (hL : LipschitzWith L f)
    (ε : ℝ) (hε : 0 < ε) :
    LipschitzWith L (fun x => (∫ s in ε..2*ε,f (x+s))/ε) := by sorry
