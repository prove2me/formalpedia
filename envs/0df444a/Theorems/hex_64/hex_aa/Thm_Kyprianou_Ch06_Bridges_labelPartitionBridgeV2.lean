-- Prove2me | Theorems.hex_64.hex_aa.Thm_Kyprianou_Ch06_Bridges_labelPartitionBridgeV2
-- name    : Kyprianou.Ch06.Bridges.labelPartitionBridgeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:27:25.879061+00:00
-- url     : https://prove2.me/theorems/64aa2672-51a7-5ac7-9481-8b8316049752
-- title:
--   Prior tail labels partition the mark space
-- statement:
--   Bridge combining strict-cut complement, cover, and positive/nonpositive disjointness for prior/tail partition in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15, label partition bridge for canonicalExcursionStrictTailRegenerationV2.

import Mathlib.Data.NNReal.Defs
import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Order.Filter.Defs
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.labelPartitionBridgeV2
    {E : Type} (s : NNReal) : ({a : NNReal × E | s < a.1} = {a : NNReal × E | a.1 ≤ s}ᶜ) ∧
    ({a : NNReal × E | a.1 ≤ s} ∪ {a : NNReal × E | s < a.1} = Set.univ) ∧
    Disjoint ({a : NNReal × E | 0 < a.1} : Set (NNReal × E)) {a : NNReal × E | a.1 ≤ 0} := by sorry
