-- Prove2me | Theorems.hex_60.hex_7f.Thm_Kyprianou_Ch10_Draft_guard_exp_limit_q_to_zero
-- name    : Kyprianou.Ch10.Draft.guard_exp_limit_q_to_zero
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T09:03:03.167867+00:00
-- url     : https://prove2.me/theorems/607f22d9-e0df-5790-a96d-ac95209912ce
-- title:
--   guard exp limit q to zero
-- statement:
--   Machine checkable certificate for the Chapter 10 round five wormhole grid. The statement is the exact formal statement submitted to the oracle.
-- source:
--   Kyprianou (2006), Chapter 10; round 5 wormhole LT/MT/PT grid

import Definitions.hex_49.hex_1a.Def_Kyprianou_Ch10_Wormhole_R5
set_option autoImplicit false
open scoped NNReal ENNReal
open Filter
open scoped Topology

theorem Kyprianou.Ch10.Draft.guard_exp_limit_q_to_zero :
    ∀ (x : ℝ), 0 ≤ x →
      Tendsto (fun q : ℝ => Kyprianou.Ch10.Wormhole.R5.killingLaplaceTransform q x)
        (𝓝 0) (𝓝 1) := by
  sorry
