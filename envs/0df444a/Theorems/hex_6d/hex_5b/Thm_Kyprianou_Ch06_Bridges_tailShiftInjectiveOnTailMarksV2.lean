-- Prove2me | Theorems.hex_6d.hex_5b.Thm_Kyprianou_Ch06_Bridges_tailShiftInjectiveOnTailMarksV2
-- name    : Kyprianou.Ch06.Bridges.tailShiftInjectiveOnTailMarksV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T09:54:04.71157+00:00
-- url     : https://prove2.me/theorems/6d5b2b70-40f4-56c3-8179-9b071a9b1ea6
-- title:
--   Tail shift is injective above the cut for excursion marks
-- statement:
--   Distinct marked labels strictly above the cut stay distinct after shifting down by s.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: Marks version of tail injectivity supports counting and measurability of the shifted marked tail.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem Kyprianou.Ch06.Bridges.tailShiftInjectiveOnTailMarksV2
    (s : NNReal) :
    Set.InjOn (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) {a | s < a.1} := by sorry
