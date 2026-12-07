-- Prove2me | Theorems.hex_bd.hex_46.Thm_Kyprianou_Ch10_Draft_guard_jumpfree_grey_bound_linear
-- name    : Kyprianou.Ch10.Draft.guard_jumpfree_grey_bound_linear
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T09:01:24.93178+00:00
-- url     : https://prove2.me/theorems/bd46ecdc-274e-5545-b738-5f6d79f897ab
-- title:
--   guard jumpfree grey bound linear
-- statement:
--   Machine checkable certificate for the Chapter 10 round five wormhole grid. The statement is the exact formal statement submitted to the oracle.
-- source:
--   Kyprianou (2006), Chapter 10; round 5 wormhole LT/MT/PT grid

import Definitions.hex_49.hex_1a.Def_Kyprianou_Ch10_Wormhole_R5
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory

theorem Kyprianou.Ch10.Draft.guard_jumpfree_grey_bound_linear :
    ∀ (d : ℝ) (v : ℝ≥0) (theta : ℝ≥0), theta ≤ 1 →
      |Kyprianou.Ch10.Mechanism.psi
          (Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism 0 d v) theta|
        ≤ (theta : ℝ) * (|d| + (v : ℝ)) := by
  sorry
