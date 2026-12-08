-- Prove2me | Theorems.hex_c4.hex_41.Thm_LoeffenRenaud2010_Bridges_actual_avram_lower_exit_clock_measurable
-- name    : LoeffenRenaud2010.Bridges.actual_avram_lower_exit_clock_measurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T08:52:21.036069+00:00
-- url     : https://prove2.me/theorems/c44133cc-29e1-5342-a15e-b2d2d54f93f3
-- title:
--   The actual lower exit clock is measurable
-- statement:
--   Pull the measurable first passage clock on the canonical real path space back to the original sample space.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Theorems.hex_14.hex_1a.Thm_LoeffenRenaud2010_Bridges_canonical_real_path_law
import Theorems.hex_e0.hex_1a.Thm_Kyprianou_Ch08_StageB_strict_passage_extended_clocks_measurable
import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_avram_lower_exit_clock_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (k : ℝ) :
    Measurable (fun w => (Kyprianou.Ch08.tauMinus X.X k w : ℝ≥0∞)) := by
  sorry
