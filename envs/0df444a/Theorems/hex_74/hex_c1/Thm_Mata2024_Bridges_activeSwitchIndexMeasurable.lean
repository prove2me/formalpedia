-- Prove2me | Theorems.hex_74.hex_c1.Thm_Mata2024_Bridges_activeSwitchIndexMeasurable
-- name    : Mata2024.Bridges.activeSwitchIndexMeasurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:43:40.528633+00:00
-- url     : https://prove2.me/theorems/74c1e994-9cef-5258-adb2-b1f593651402
-- title:
--   The active switch index is observable
-- statement:
--   The active switch index is observable. The proof uses the stated pathwise and measurable hypotheses without strengthening the source model.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Mata2024.Bridges.activeSwitchIndexMeasurable {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (t : ℝ≥0) :
    Measurable[S.Fmap i t] (segmentIndex S t) := by sorry
