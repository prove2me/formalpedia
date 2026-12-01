-- Prove2me | Theorems.hex_61.hex_18.Thm_Kyprianou_Ch06_Bridges_labelPosLeDisjointV2
-- name    : Kyprianou.Ch06.Bridges.labelPosLeDisjointV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:21:05.664594+00:00
-- url     : https://prove2.me/theorems/61184e71-77c2-51bd-a557-a0576f9b4e21
-- title:
--   Positive and nonpositive labels are disjoint
-- statement:
--   Positive labels and nonpositive labels never overlap. Needed for prior/tail strict-cut separation in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15, strict-cut disjointness for canonicalExcursionStrictTailRegenerationV2.

import Mathlib.Data.NNReal.Defs
import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Order.Filter.Defs
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.labelPosLeDisjointV2
    {E : Type} : Disjoint ({a : NNReal × E | 0 < a.1} : Set (NNReal × E)) {a : NNReal × E | a.1 ≤ 0} := by sorry
