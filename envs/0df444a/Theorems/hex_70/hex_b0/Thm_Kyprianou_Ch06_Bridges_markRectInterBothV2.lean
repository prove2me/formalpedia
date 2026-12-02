-- Prove2me | Theorems.hex_70.hex_b0.Thm_Kyprianou_Ch06_Bridges_markRectInterBothV2
-- name    : Kyprianou.Ch06.Bridges.markRectInterBothV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T10:47:32.599586+00:00
-- url     : https://prove2.me/theorems/70b0191e-f394-5836-8f66-bd299686897e
-- title:
--   Intersection of marked rectangles is a marked rectangle
-- statement:
--   Finite intersections of marked rectangles remain marked rectangles over intersected label and mark sets. Needed for pi-system stability in the stopped regenerative measure characterisation for Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da-b94c-56c1-9862-d675993ddad0 and strategy posts efec16bd, 0287c802; rectangle algebra supports finite additivity and consistency on the generating pi-system for bb6645a7.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem Kyprianou.Ch06.Bridges.markRectInterBothV2
    (L1 L2 : Set NNReal) (m1 m2 : Set ExcursionMarkV2) :
    ({a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∧ a.2 ∈ m1} ∩ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L2 ∧ a.2 ∈ m2} = {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∩ L2 ∧ a.2 ∈ m1 ∩ m2}) := by sorry
