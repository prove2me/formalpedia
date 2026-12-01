-- Prove2me | Theorems.hex_b5.hex_49.Thm_Kyprianou_Ch06_Bridges_labelLeLtUnionV2
-- name    : Kyprianou.Ch06.Bridges.labelLeLtUnionV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:25:41.773809+00:00
-- url     : https://prove2.me/theorems/b5495592-8190-535c-b8cb-b345c697380f
-- title:
--   Prior and tail labels cover all labels
-- statement:
--   Every label is either prior (<=s) or tail (>s). Needed for prior/tail cover in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15, prior/tail cover for canonicalExcursionStrictTailRegenerationV2.

import Mathlib.Data.NNReal.Defs
import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Order.Filter.Defs
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.labelLeLtUnionV2
    {E : Type} (s : NNReal) : {a : NNReal × E | a.1 ≤ s} ∪ {a : NNReal × E | s < a.1} = Set.univ := by sorry
