-- Prove2me | Theorems.hex_a7.hex_d6.Thm_Kyprianou_Ch06_WorkerC2_prodSplitWithShiftedSuffix
-- name    : Kyprianou.Ch06.WorkerC2.prodSplitWithShiftedSuffix
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:01:00.313987+00:00
-- url     : https://prove2.me/theorems/a7d605f5-6838-589a-b523-c01adde67021
-- title:
--   Product split with shifted suffix
-- statement:
--   Product split over range(j+1+k) with suffix reindexed as j+(i+1). Product analogue of 28e873ed for f9e8133c independence clause (board M16 0d1689fc).
-- source:
--   Kyprianou Ch.6 irregular product suffix; board M16 post 0d1689fc. Small file, no monolith.

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Real.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC2.prodSplitWithShiftedSuffix (f : Nat → Real) (j k : Nat) : ∏ i ∈ Finset.range (j + 1 + k), f i = (∏ i ∈ Finset.range (j + 1), f i) * ∏ i ∈ Finset.range k, f (j + (i + 1)) := by sorry
