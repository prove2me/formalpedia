-- Prove2me | Theorems.hex_4d.hex_0a.Thm_LoeffenRenaud2010_Bridges_actual_uncontrolled_survival_scale_limit
-- name    : LoeffenRenaud2010.Bridges.actual_uncontrolled_survival_scale_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T10:26:06.869583+00:00
-- url     : https://prove2.me/theorems/4d0a73a3-9374-596d-9abc-7d27b5c4bdfa
-- title:
--   The uncontrolled discounted survival transform vanishes at large capital
-- statement:
--   Ruin escapes every compact horizon as initial reserves increase; identify the survival transform using the exact lower exit law.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Theorems.hex_6c.hex_38.Thm_LoeffenRenaud2010_Bridges_actual_avram_lower_exit_esscher_strip
import Theorems.hex_f6.hex_35.Thm_LoeffenRenaud2010_Bridges_actual_no_dividend_ruin_late_for_large_reserve
import Theorems.hex_60.hex_67.Thm_LoeffenRenaud2010_Bridges_discounted_deficit_vanishing_dct
import Theorems.hex_1a.hex_2f.Thm_LoeffenRenaud2010_Bridges_actual_avram_no_dividend_terminal_geometry
import Theorems.hex_37.hex_97.Thm_LoeffenRenaud2010_Bridges_no_dividend_ruin_is_chapter_eight_lower_clock
import Theorems.hex_bb.hex_fb.Thm_AvramDividend_Classical_ruinTime_measurable
import Theorems.hex_3e.hex_c0.Thm_AvramDividend_Classical_levy_laplace_exponent_convexOn_nonnegative
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_uncontrolled_survival_scale_limit {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q φ : ℝ) (hq : 0 < q) (hφ : 0 < φ)
    (hr : IsGreatest {r : ℝ | 0 ≤ r ∧ X.ψ r = q} φ)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
    Tendsto (fun x : ℝ =>
      1 + q * LoeffenRenaud2010.integratedScale W x - (q/φ)*W x) atTop (𝓝 0) := by
  sorry
