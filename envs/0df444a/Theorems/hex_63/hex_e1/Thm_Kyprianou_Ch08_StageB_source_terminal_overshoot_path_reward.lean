-- Prove2me | Theorems.hex_63.hex_e1.Thm_Kyprianou_Ch08_StageB_source_terminal_overshoot_path_reward
-- name    : Kyprianou.Ch08.StageB.source_terminal_overshoot_path_reward
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:28:57.467713+00:00
-- url     : https://prove2.me/theorems/63e1cfaf-498e-526a-a3a9-39315581acb3
-- title:
--   Measurable bounded path reward for downward overshoot
-- statement:
--   For every initial point and overshoot bound, a measurable path reward bounded by zero and one records exactly finite downward passage with terminal overshoot at most the bound on right-continuous paths.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Exercise 8.12 (supporting result).

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance

open MeasureTheory Set Filter Kyprianou.Ch06 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.source_terminal_overshoot_path_reward (a y : ℝ) :
    ∃ reward : (ℝ≥0 → ℝ) → ℝ, Measurable reward ∧
      (∀ f, 0 ≤ reward f ∧ reward f ≤ 1) ∧
      ∀ f : ℝ≥0 → ℝ, (∀ t, ContinuousWithinAt f (Ici t) t) →
        let T := tauMinus (fun s (_ : Unit) => a + f s) 0 ()
        reward f = if T ≠ ⊤ ∧ -(a + f (T.untopD 0)) ≤ y then 1 else 0 := by sorry
