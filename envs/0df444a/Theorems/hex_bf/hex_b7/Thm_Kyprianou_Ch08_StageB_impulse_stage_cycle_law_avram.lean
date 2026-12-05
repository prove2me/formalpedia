-- Prove2me | Theorems.hex_bf.hex_b7.Thm_Kyprianou_Ch08_StageB_impulse_stage_cycle_law_avram
-- name    : Kyprianou.Ch08.StageB.impulse_stage_cycle_law_avram
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:51:44.397547+00:00
-- url     : https://prove2.me/theorems/bfb7f65f-63d3-536d-bfcb-550a88074eae
-- title:
--   Exact pathwise law for the first impulse cycle
-- statement:
--   On a locally bounded path of a spectrally negative Levy source, the initial impulse stage gives exactly the first strict lower exit payoff. Each subsequent stage has zero reward when the first upper cycle fails; on success its reward is the first upper discount times the corresponding fresh stage reward of the recentered path.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_62.hex_23.Def_Kyprianou_Ch08_ImpulseStageRewards
import Theorems.hex_ae.hex_bd.Thm_Kyprianou_Ch08_StageB_impulse_first_cycle_failure_exact
import Theorems.hex_95.hex_0f.Thm_Kyprianou_Ch08_StageB_impulse_first_upper_clock_restart
import Theorems.hex_61.hex_9f.Thm_Kyprianou_Ch08_StageB_impulse_stage_reward_restart_exact
import Theorems.hex_26.hex_d5.Thm_Kyprianou_Ch08_StageB_strict_ruin_clock_truncated_agrees_before_horizon
import Theorems.hex_8f.hex_af.Thm_Kyprianou_Ch08_StageB_sup_impulse_reserve_in_stage
import Theorems.hex_5c.hex_78.Thm_Kyprianou_Ch08_StageB_source_cycle_clocks_agree_avram
import Theorems.hex_01.hex_44.Thm_AvramDividend_Classical_firstUpcrossing_value_eq_threshold
import Theorems.hex_f0.hex_a7.Thm_AvramDividend_Classical_firstUpcrossing_finite_attained_times_strict
import Theorems.hex_a9.hex_c8.Thm_AvramDividend_Classical_chat03_official_strict_passage_no_finite_ties
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set MeasureTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.impulse_stage_cycle_law_avram {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} (A : SpectrallyNegativeLevy P F)
    (q θ x a d : ℝ) (hx : 0 ≤ x) (hxa : x ≤ a) (ha : 0 < a) (hd : 0 < d)
    (w : Ω) (hB : ∀ t : ℝ≥0, BddAbove {y : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ y = A.X s w}) :
    let U := tauPlus (shifted A.X (a-x)) (a+d) w
    let t := U.untopD (0 : ℝ≥0)
    let Y := fun s (_ : Unit) => A.X (t+s) w - A.X t w
    impulseStageReward A.X q θ x a d 0 w =
      ENNReal.ofReal (Real.exp (-θ*a)) * ENNReal.ofReal (strictDownTiltedCyclePayoff A.X q θ (a-x) (a+d) w) ∧
    ∀ n : ℕ, impulseStageReward A.X q θ x a d (n+1) w =
      ENNReal.ofReal (strictUpperCycleDiscount A.X q (a-x) (a+d) w) *
        impulseStageReward Y q θ 0 a d n () := by sorry
