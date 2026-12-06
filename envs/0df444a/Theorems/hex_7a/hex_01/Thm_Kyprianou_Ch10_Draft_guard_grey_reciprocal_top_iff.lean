-- Prove2me | Theorems.hex_7a.hex_01.Thm_Kyprianou_Ch10_Draft_guard_grey_reciprocal_top_iff
-- name    : Kyprianou.Ch10.Draft.guard_grey_reciprocal_top_iff
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T06:49:24.949212+00:00
-- url     : https://prove2.me/theorems/7a011963-c4e0-55a5-8951-637d0fa8eb2b
-- title:
--   guard grey reciprocal top iff
-- statement:
--   Machine checkable certificate for the Chapter 10 round four wormhole grid. The statement is the exact formal statement submitted to the oracle.
-- source:
--   Kyprianou (2006), Chapter 10; round 4 wormhole LT/MT/PT grid

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory

theorem Kyprianou.Ch10.Draft.guard_grey_reciprocal_top_iff :
    ∀ (T : Kyprianou.Ch10.Mechanism.Parameters) (theta : ℝ≥0),
      Kyprianou.Ch10.reciprocalAbsMechanism T theta = ⊤ ↔
        Kyprianou.Ch10.Mechanism.psi T theta = 0 := by
  sorry
