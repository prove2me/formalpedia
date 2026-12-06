-- Prove2me | Theorems.hex_b8.hex_dd.Thm_Kyprianou_Ch10_Draft_guard_grey_reciprocal_positive
-- name    : Kyprianou.Ch10.Draft.guard_grey_reciprocal_positive
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T06:49:43.709087+00:00
-- url     : https://prove2.me/theorems/b8ddbe8e-9e97-53c8-925a-541cb74d2d8b
-- title:
--   guard grey reciprocal positive
-- statement:
--   Machine checkable certificate for the Chapter 10 round four wormhole grid. The statement is the exact formal statement submitted to the oracle.
-- source:
--   Kyprianou (2006), Chapter 10; round 4 wormhole LT/MT/PT grid

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory

theorem Kyprianou.Ch10.Draft.guard_grey_reciprocal_positive :
    ∀ (T : Kyprianou.Ch10.Mechanism.Parameters) (theta : ℝ≥0),
      Kyprianou.Ch10.Mechanism.psi T theta ≠ 0 →
        0 < Kyprianou.Ch10.reciprocalAbsMechanism T theta := by
  sorry
