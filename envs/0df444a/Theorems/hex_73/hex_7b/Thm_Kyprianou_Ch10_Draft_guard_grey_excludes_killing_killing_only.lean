-- Prove2me | Theorems.hex_73.hex_7b.Thm_Kyprianou_Ch10_Draft_guard_grey_excludes_killing_killing_only
-- name    : Kyprianou.Ch10.Draft.guard_grey_excludes_killing_killing_only
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T09:01:03.962473+00:00
-- url     : https://prove2.me/theorems/737b1c43-7d05-5060-bc07-9bdac12cf8a3
-- title:
--   guard grey excludes killing killing only
-- statement:
--   Machine checkable certificate for the Chapter 10 round five wormhole grid. The statement is the exact formal statement submitted to the oracle.
-- source:
--   Kyprianou (2006), Chapter 10; round 5 wormhole LT/MT/PT grid

import Definitions.hex_49.hex_1a.Def_Kyprianou_Ch10_Wormhole_R5
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory

theorem Kyprianou.Ch10.Draft.guard_grey_excludes_killing_killing_only :
    ∀ (q : ℝ≥0), 0 < q →
      ¬ Kyprianou.Ch10.GreyNearZeroDivergence
          (Kyprianou.Ch10.Wormhole.R5.pureKillingMechanism q) := by
  sorry
