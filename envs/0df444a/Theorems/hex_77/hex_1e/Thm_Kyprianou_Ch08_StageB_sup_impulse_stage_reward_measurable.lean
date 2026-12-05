-- Prove2me | Theorems.hex_77.hex_1e.Thm_Kyprianou_Ch08_StageB_sup_impulse_stage_reward_measurable
-- name    : Kyprianou.Ch08.StageB.sup_impulse_stage_reward_measurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:46:52.876689+00:00
-- url     : https://prove2.me/theorems/771ec6a5-f2fd-5021-b5cd-0c6fe1af5d22
-- title:
--   Measurable stage reward of the actual dividend grid policy
-- statement:
--   The terminal reward charged to any specified grid dividend cycle is measurable.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_62.hex_23.Def_Kyprianou_Ch08_ImpulseStageRewards
import Theorems.hex_af.hex_87.Thm_Kyprianou_Ch08_StageB_sup_impulse_payoff_measurable
import Theorems.hex_55.hex_21.Thm_Kyprianou_Ch08_StageB_sup_impulse_ruin_measurable
import Theorems.hex_e0.hex_1a.Thm_Kyprianou_Ch08_StageB_strict_passage_extended_clocks_measurable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

set_option autoImplicit false
open Set Filter Topology MeasureTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.sup_impulse_stage_reward_measurable {Ω : Type} [MeasurableSpace Ω] (X : ℝ≥0 → Ω → ℝ)
    (q θ x a d : ℝ) (hd : 0 < d)
    (hm : ∀ t, Measurable (X t))
    (hr : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (hb : ∀ (w : Ω) (t : ℝ≥0), BddAbove {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = X s w})
    (n : ℕ) : Measurable (impulseStageReward X q θ x a d n) := by sorry
