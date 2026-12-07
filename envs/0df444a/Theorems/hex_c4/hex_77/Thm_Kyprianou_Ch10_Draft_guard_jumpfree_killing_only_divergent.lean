-- Prove2me | Theorems.hex_c4.hex_77.Thm_Kyprianou_Ch10_Draft_guard_jumpfree_killing_only_divergent
-- name    : Kyprianou.Ch10.Draft.guard_jumpfree_killing_only_divergent
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T09:01:05.874491+00:00
-- url     : https://prove2.me/theorems/c4776005-a3de-5658-87aa-1cc2e5814f5f
-- title:
--   guard jumpfree killing only divergent
-- statement:
--   Machine checkable certificate for the Chapter 10 round five wormhole grid. The statement is the exact formal statement submitted to the oracle.
-- source:
--   Kyprianou (2006), Chapter 10; round 5 wormhole LT/MT/PT grid

import Definitions.hex_49.hex_1a.Def_Kyprianou_Ch10_Wormhole_R5
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory

theorem Kyprianou.Ch10.Draft.guard_jumpfree_killing_only_divergent :
    Kyprianou.Ch10.GreyNearZeroDivergence
      (Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism 0 0 0) := by
  sorry
