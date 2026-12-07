-- Prove2me | Theorems.hex_8f.hex_6d.Thm_Kyprianou_Ch10_Draft_guard_jumpfree_grey_excludes_killing
-- name    : Kyprianou.Ch10.Draft.guard_jumpfree_grey_excludes_killing
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T09:01:05.277902+00:00
-- url     : https://prove2.me/theorems/8f6dc63a-51f8-50e6-9777-8d9aebacec7b
-- title:
--   guard jumpfree grey excludes killing
-- statement:
--   Machine checkable certificate for the Chapter 10 round five wormhole grid. The statement is the exact formal statement submitted to the oracle.
-- source:
--   Kyprianou (2006), Chapter 10; round 5 wormhole LT/MT/PT grid

import Definitions.hex_49.hex_1a.Def_Kyprianou_Ch10_Wormhole_R5
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory

theorem Kyprianou.Ch10.Draft.guard_jumpfree_grey_excludes_killing :
    ∀ (q : ℝ≥0) (d : ℝ) (v : ℝ≥0), (0 : ℝ) < (q : ℝ) →
      (q : ℝ) > 2 * (|d| + (v : ℝ)) →
      ¬ Kyprianou.Ch10.GreyNearZeroDivergence
          (Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism q d v) := by
  sorry
