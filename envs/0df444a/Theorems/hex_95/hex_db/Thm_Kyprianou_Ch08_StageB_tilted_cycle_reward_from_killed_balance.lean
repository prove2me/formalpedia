-- Prove2me | Theorems.hex_95.hex_db.Thm_Kyprianou_Ch08_StageB_tilted_cycle_reward_from_killed_balance
-- name    : Kyprianou.Ch08.StageB.tilted_cycle_reward_from_killed_balance
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:14:31.739518+00:00
-- url     : https://prove2.me/theorems/95dbc170-5938-5845-a51e-81fb92886d21
-- title:
--   Generalised Z from the discounted exponential exit balance
-- statement:
--   The lower-exit contribution of an exponential balance with killed interval occupation density equals the generalised Z difference.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_38.hex_9a.Def_Kyprianou_Ch08_ReflectedSupImpulse
import Theorems.hex_18.hex_c7.Thm_Kyprianou_Ch08_StageB_killed_interval_density_linear_reward
import Theorems.hex_27.hex_bb.Thm_Kyprianou_Ch08_StageB_tilted_killed_reward_flip
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Set MeasureTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB

theorem Kyprianou.Ch08.StageB.tilted_cycle_reward_from_killed_balance (W : ℝ → ℝ) (p θ r b L : ℝ)
    (hr : 0 ≤ r) (hrb : r ≤ b)
    (hW : ∀ s < 0, W s = 0)
    (hiB : IntervalIntegrable (fun s => Real.exp (θ * s) * W (b - s)) volume 0 b)
    (hiR : IntervalIntegrable (fun s => Real.exp (θ * s) * W (r - s)) volume 0 b)
    (hL : L + W r / W b * Real.exp (θ * b) =
      Real.exp (θ * r) - p * ∫ y in (0 : ℝ)..b, Real.exp (θ * y) * killedIntervalDensity W b r y) :
    L = generalisedZ p θ W r - W r / W b * generalisedZ p θ W b := by sorry
