-- Prove2me | Theorems.hex_d7.hex_e4.Thm_Kyprianou_Ch10_Draft_guard_survival_exp_zero_rate
-- name    : Kyprianou.Ch10.Draft.guard_survival_exp_zero_rate
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T09:01:03.067484+00:00
-- url     : https://prove2.me/theorems/d7e4facf-85b1-5bc8-a45c-13269b6b7707
-- title:
--   guard survival exp zero rate
-- statement:
--   Machine checkable certificate for the Chapter 10 round five wormhole grid. The statement is the exact formal statement submitted to the oracle.
-- source:
--   Kyprianou (2006), Chapter 10; round 5 wormhole LT/MT/PT grid

import Definitions.hex_49.hex_1a.Def_Kyprianou_Ch10_Wormhole_R5
set_option autoImplicit false
open scoped NNReal ENNReal
open Filter

theorem Kyprianou.Ch10.Draft.guard_survival_exp_zero_rate :
    ∀ (x : ℝ), Kyprianou.Ch10.Wormhole.R5.killingLaplaceTransform 0 x = 1 := by
  sorry
