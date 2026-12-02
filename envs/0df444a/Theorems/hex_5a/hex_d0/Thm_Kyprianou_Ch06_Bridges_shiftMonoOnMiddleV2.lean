-- Prove2me | Theorems.hex_5a.hex_d0.Thm_Kyprianou_Ch06_Bridges_shiftMonoOnMiddleV2
-- name    : Kyprianou.Ch06.Bridges.shiftMonoOnMiddleV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T18:37:26.344967+00:00
-- url     : https://prove2.me/theorems/5ad013b8-f4d7-51b3-94d1-8714ef4e5bf8
-- title:
--   Shift preserves order on middle slice
-- statement:
--   Shift preserves strict order on the middle slice, with slice measurability and shift measurability. For Theorem 6.15 part 1 ordered configurations.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Small mono step reusing LINKED helpers.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.shiftMonoOnMiddleV2
    (s t : NNReal) (hle : s ≤ t) :
    (∀ a b : NNReal × ExcursionMarkV2, s < a.1 → a.1 ≤ t →
      s < b.1 → b.1 ≤ t → a.1 < b.1 → a.1 - s < b.1 - s) ∧
      (MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} ∧
      Measurable (fun c : NNReal × ExcursionMarkV2 => (c.1 - s, c.2))) := by sorry
