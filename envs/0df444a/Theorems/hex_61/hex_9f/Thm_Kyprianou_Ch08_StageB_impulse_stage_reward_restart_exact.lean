-- Prove2me | Theorems.hex_61.hex_9f.Thm_Kyprianou_Ch08_StageB_impulse_stage_reward_restart_exact
-- name    : Kyprianou.Ch08.StageB.impulse_stage_reward_restart_exact
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:47:59.226102+00:00
-- url     : https://prove2.me/theorems/619ff62b-8eaf-554e-a268-707642a74096
-- title:
--   A successful first record reindexes the exact terminal cycle reward
-- statement:
--   After a successful first dividend and its exact reserve and ruin-clock restart, cycle n plus one pays its shifted cycle n reward multiplied by the first time discount.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_62.hex_23.Def_Kyprianou_Ch08_ImpulseStageRewards
import Theorems.hex_20.hex_af.Thm_Kyprianou_Ch08_StageB_strict_upper_clock_translates_after_safe_prefix
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Set Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.impulse_stage_reward_restart_exact {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (w : Ω)
    (q θ x a d : ℝ) (hd : 0 < d) (T : ℝ≥0)
    (hT : tauPlus X (x+d) w = (T : WithTop ℝ≥0))
    (hAt : X T w = x+d) (hpre : ∀ s ≤ T, X s w ≤ x+d) :
    let Y := fun s (_ : Unit) => X (T+s) w - X T w
    (∀ s, supImpulseReserve X x a d (T+s) w = supImpulseReserve Y 0 a d s ()) →
    @Eq ℝ≥0∞ (supImpulseRuin X x a d w)
      ((T : ℝ≥0∞) + (show ℝ≥0∞ from supImpulseRuin Y 0 a d ())) →
    ∀ n, impulseStageReward X q θ x a d (n+1) w =
      ENNReal.ofReal (Real.exp (-q*(T : ℝ))) * impulseStageReward Y q θ 0 a d n () := by sorry
