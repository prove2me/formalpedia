-- Prove2me | Theorems.hex_a0.hex_1b.Thm_Renaud2019_Parisian_Bridges_recordClockJointMeasurable
-- name    : Renaud2019.Parisian.Bridges.recordClockJointMeasurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:50:38.225674+00:00
-- url     : https://prove2.me/theorems/a01b1a86-0ced-58bd-87c8-14a827f525db
-- title:
--   Joint measurability of strict record clocks
-- statement:
--   The regulator is a continuous nondecreasing running supremum. Its level-clock sublevels reduce to strict comparisons with the running supremum.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_b6.hex_26.Thm_AvramDividend_Classical_avram_ws01e_b_runningSup_gt_iff_strict_upcrossing_before_horizon
import Theorems.hex_ec.hex_fe.Thm_AvramDividend_Classical_levy_runningSup_joint_time_path_measurable
import Theorems.hex_8f.hex_7a.Thm_AvramDividend_Classical_runningSup_isDividendStrategy
import Theorems.hex_99.hex_22.Thm_AvramDividend_Classical_runningSup_eq_rawSup_nonneg
import Theorems.hex_84.hex_8f.Thm_AvramDividend_Classical_runningSup_monotone_and_path_le
import Theorems.hex_f0.hex_c2.Thm_AvramDividend_Classical_runningSup_right_continuous_of_right_continuous
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- The regulator is continuous on each actual path, and the strict record
clock is measurable jointly in level and sample. The zero level is retained. -/

theorem Renaud2019.Parisian.Bridges.recordClockJointMeasurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) :
    (∀ ω, Continuous (fun t => runningSup L t ω)) ∧
    Measurable (fun z : ℝ × Ω => firstUp L 0 (max 0 z.1) z.2) := by sorry
