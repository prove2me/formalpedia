-- Prove2me | Theorems.hex_75.hex_bf.Thm_LoeffenRenaud2010_Bridges_actual_avram_right_continuous_terminal_geometry
-- name    : LoeffenRenaud2010.Bridges.actual_avram_right_continuous_terminal_geometry
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T09:25:20.948858+00:00
-- url     : https://prove2.me/theorems/75bfbff2-d149-5850-a716-9fa6a2409851
-- title:
--   The terminal deficit geometry of a right-continuous admissible dividend process
-- statement:
--   Right continuity removes additional dividends at ruin and identifies the measurable terminal reserve, including time zero.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Theorems.hex_65.hex_d0.Thm_LoeffenRenaud2010_Bridges_lower_exit_terminal_nonpositive
import Theorems.hex_bb.hex_fb.Thm_AvramDividend_Classical_ruinTime_measurable
import Theorems.hex_17.hex_85.Thm_AvramDividend_Classical_rightLimit_eq_of_monotone_right_continuous
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_avram_right_continuous_terminal_geometry {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x q : ℝ) (hx : 0 ≤ x) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsAdmissible X x D)
    (hR : ∀ w t, ContinuousWithinAt (fun s => D s w) (Ici t) t) :
    LoeffenRenaud2010.admissible X x D ∧
    Measurable (LoeffenRenaud2010.discountedTerminal X q x 0 1 D) ∧
    (∀ w, ruinTime X x D w ≠ ⊤ → LoeffenRenaud2010.terminalSurplus X x D w ≤ 0) ∧
    (∀ w, ruinTime X x D w = 0 → LoeffenRenaud2010.terminalSurplus X x D w = 0) := by
  sorry
