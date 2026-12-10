-- Prove2me | Theorems.hex_64.hex_96.Thm_Mata2024_Bridges_pathMeasureSupportNonnegative
-- name    : Mata2024.Bridges.pathMeasureSupportNonnegative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:31:33.492275+00:00
-- url     : https://prove2.me/theorems/64967a80-9306-5a19-8cc4-5dab61aaea8c
-- title:
--   Support and sigma-finiteness of a regulator path measure
-- statement:
--   Support and sigma-finiteness of a regulator path measure. The statement preserves the exact path and measurability assumptions of the clock reduction.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.pathMeasureSupportNonnegative (A : ℝ≥0 → ℝ) (hAm : Monotone A) (hA0 : 0 ≤ A 0)
    (hAr : ∀ t, ContinuousWithinAt A (Ici t) t) :
    (∀ᵐ t : ℝ ∂pathMeasure A, 0 ≤ t) ∧ SFinite (pathMeasure A) := by sorry
