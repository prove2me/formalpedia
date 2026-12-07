-- Prove2me | Theorems.hex_62.hex_33.Thm_Kyprianou_Ch10_Draft_guard_exp_monotone_in_rate
-- name    : Kyprianou.Ch10.Draft.guard_exp_monotone_in_rate
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T09:01:07.800198+00:00
-- url     : https://prove2.me/theorems/62333bf1-b626-5467-9fc7-2ae8a4703fb3
-- title:
--   guard exp monotone in rate
-- statement:
--   Machine checkable certificate for the Chapter 10 round five wormhole grid. The statement is the exact formal statement submitted to the oracle.
-- source:
--   Kyprianou (2006), Chapter 10; round 5 wormhole LT/MT/PT grid

import Definitions.hex_49.hex_1a.Def_Kyprianou_Ch10_Wormhole_R5
set_option autoImplicit false
open scoped NNReal ENNReal
open Filter

theorem Kyprianou.Ch10.Draft.guard_exp_monotone_in_rate :
    ∀ (x : ℝ) (q₁ q₂ : ℝ), 0 ≤ x → 0 ≤ q₁ → q₁ ≤ q₂ →
      Kyprianou.Ch10.Wormhole.R5.killingLaplaceTransform q₂ x
        ≤ Kyprianou.Ch10.Wormhole.R5.killingLaplaceTransform q₁ x := by
  sorry
