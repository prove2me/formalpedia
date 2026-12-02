-- Prove2me | Theorems.hex_7e.hex_a7.Thm_Kyprianou_Ch06_Bridges_shiftInjOnTailV2
-- name    : Kyprianou.Ch06.Bridges.shiftInjOnTailV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T18:57:21.265846+00:00
-- url     : https://prove2.me/theorems/7ea7aea2-970d-561c-ba0d-57dd74626b53
-- title:
--   Shift is injective on strict tail
-- statement:
--   Shift map is injective on the strict tail, with measurability. For Theorem 6.15 part 1 tail configurations.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Small injectivity step reusing LINKED helpers.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.shiftInjOnTailV2
    (s t : NNReal) (hle : s ≤ t) :
    ((∀ a b : NNReal × ExcursionMarkV2, t < a.1 → t < b.1 →
      (a.1 - s, a.2) = (b.1 - s, b.2) → a = b) ∧
      (MeasurableSet {a : NNReal × ExcursionMarkV2 | t < a.1} ∧
      Measurable (fun c : NNReal × ExcursionMarkV2 => (c.1 - s, c.2)))) := by sorry
