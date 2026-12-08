-- Prove2me | Theorems.hex_92.hex_27.Thm_LoeffenRenaud2010_Bridges_actual_avram_barrier_reflected_terminal_payoff
-- name    : LoeffenRenaud2010.Bridges.actual_avram_barrier_reflected_terminal_payoff
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T09:55:35.800723+00:00
-- url     : https://prove2.me/theorems/92274a2e-fb51-5709-ac20-95db33876c86
-- title:
--   Original stopped barrier payoff equals the reflected drawdown payoff
-- statement:
--   Use the exact original right-limit dividend, the reflected path identity and the common strict ruin clock.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Theorems.hex_75.hex_e2.Thm_Kyprianou_Ch08_StageB_avramBarrierReserveAndRuin_eq_reflectedSupExit
import Theorems.hex_74.hex_15.Thm_AvramDividend_Classical_barrierStrategy_right_continuous_of_le
import Theorems.hex_32.hex_b4.Thm_AvramDividend_Classical_barrierStrategy_admissibleLe_nonnegative_barrier
import Theorems.hex_17.hex_85.Thm_AvramDividend_Classical_rightLimit_eq_of_monotone_right_continuous
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_avram_barrier_reflected_terminal_payoff {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q θ b x : ℝ) (hx : 0 ≤ x) (hxb : x ≤ b) (w : Ω) :
    (let D := barrierStrategy X x b
     let t := ruinTime X x D w
     if t = ⊤ then 0 else
        Real.exp (-q*t.toReal + θ*LoeffenRenaud2010.terminalSurplus X x D w)) =
      Real.exp (θ*b) * Kyprianou.Ch08.StageB.reflectedSupJointPayoff X.X q θ (b-x) b w := by
  sorry
