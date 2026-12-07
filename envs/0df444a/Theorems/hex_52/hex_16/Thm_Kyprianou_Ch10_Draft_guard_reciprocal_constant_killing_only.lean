-- Prove2me | Theorems.hex_52.hex_16.Thm_Kyprianou_Ch10_Draft_guard_reciprocal_constant_killing_only
-- name    : Kyprianou.Ch10.Draft.guard_reciprocal_constant_killing_only
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T09:01:03.137095+00:00
-- url     : https://prove2.me/theorems/52165ff8-a401-575e-bce3-ec1547a8344c
-- title:
--   guard reciprocal constant killing only
-- statement:
--   Machine checkable certificate for the Chapter 10 round five wormhole grid. The statement is the exact formal statement submitted to the oracle.
-- source:
--   Kyprianou (2006), Chapter 10; round 5 wormhole LT/MT/PT grid

import Definitions.hex_49.hex_1a.Def_Kyprianou_Ch10_Wormhole_R5
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory

theorem Kyprianou.Ch10.Draft.guard_reciprocal_constant_killing_only :
    ∀ (q : ℝ≥0) (theta : ℝ≥0), 0 < q →
      Kyprianou.Ch10.reciprocalAbsMechanism
          (Kyprianou.Ch10.Wormhole.R5.pureKillingMechanism q) theta
        = ENNReal.ofReal (1 / |-(q : ℝ)|) := by
  sorry
