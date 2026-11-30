-- Prove2me | Theorems.hex_6b.hex_e3.Thm_AvramDividend_Classical_avram_locmoll_band_step_integral_weights
-- name    : AvramDividend.Classical.avram_locmoll_band_step_integral_weights
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:15:04.055115+00:00
-- url     : https://prove2.me/theorems/6be3fb40-b9c5-465d-a392-dd1510fddee3
-- title:
--   Finite measurable interval indicator sum integrates exactly against a finite measure
-- statement:
--   Finite measurable interval indicator sum integrates exactly against a finite measure
-- source:
--   Exact physical dividend cell certificate 26046577-5352-401a-93c1-5e0820265669

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_band_step_integral_weights
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (v : ℕ → ℝ) (N : ℕ) (f : ℕ → ℝ) :
    (∫ t, ∑ i ∈ Finset.range N,
      (Ioc (v i) (v (i+1))).indicator (fun _ : ℝ => f i) t ∂μ) =
        ∑ i ∈ Finset.range N, (μ (Ioc (v i) (v (i+1)))).toReal * f i := by sorry
