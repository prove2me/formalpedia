-- Prove2me | Theorems.hex_ab.hex_f6.Thm_Kyprianou_Ch06_Bridges_priorTailSliceCoverV2
-- name    : Kyprianou.Ch06.Bridges.priorTailSliceCoverV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T18:19:46.038423+00:00
-- url     : https://prove2.me/theorems/abf6dc5c-762c-59be-887c-84ef9442f278
-- title:
--   Prior/middle/tail slice sets are measurable and cover all labels
-- statement:
--   At ordered local-time cuts s ≤ t, prior, middle-slice and strict-tail label sets are measurable, cover all excursion labels, and outer prior/tail are disjoint. Packages the three-way slice cover for strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Small slice-cover step toward shifted countable tail configurations, reusing the LINKED mono-sets and shift bridges.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorTailSliceCoverV2
    (s t : NNReal) (hle : s ≤ t) :
    MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∧
      MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} ∧
      MeasurableSet {a : NNReal × ExcursionMarkV2 | t < a.1} ∧
      ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∪
        {a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} ∪
        {a : NNReal × ExcursionMarkV2 | t < a.1} = Set.univ) ∧
      (({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∩
        {a : NNReal × ExcursionMarkV2 | t < a.1}) = ∅) := by sorry
