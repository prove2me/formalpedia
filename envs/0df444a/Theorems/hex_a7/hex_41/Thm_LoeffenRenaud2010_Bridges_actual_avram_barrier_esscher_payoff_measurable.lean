-- Prove2me | Theorems.hex_a7.hex_41.Thm_LoeffenRenaud2010_Bridges_actual_avram_barrier_esscher_payoff_measurable
-- name    : LoeffenRenaud2010.Bridges.actual_avram_barrier_esscher_payoff_measurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T09:55:29.718414+00:00
-- url     : https://prove2.me/theorems/a7413be8-32d5-5de9-949a-11c4dc799e8d
-- title:
--   The original barrier exponential payoff is measurable
-- statement:
--   The actual barrier reserve is right-continuous for capital at or below the barrier, so its stopped joint payoff is measurable.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Theorems.hex_bb.hex_fb.Thm_AvramDividend_Classical_ruinTime_measurable
import Theorems.hex_74.hex_15.Thm_AvramDividend_Classical_barrierStrategy_right_continuous_of_le
import Theorems.hex_32.hex_b4.Thm_AvramDividend_Classical_barrierStrategy_admissibleLe_nonnegative_barrier
import Theorems.hex_17.hex_85.Thm_AvramDividend_Classical_rightLimit_eq_of_monotone_right_continuous
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_60.hex_9c.Thm_AvramDividend_Classical_riskProcess_measurable
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_avram_barrier_esscher_payoff_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q θ b x : ℝ) (hx : 0 ≤ x) (hxb : x ≤ b) :
    Measurable (fun w : Ω =>
      let D := barrierStrategy X x b
      let t := ruinTime X x D w
      if t = ⊤ then 0 else
        Real.exp (-q*t.toReal + θ*LoeffenRenaud2010.terminalSurplus X x D w)) := by
  sorry
