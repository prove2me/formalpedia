-- Prove2me | Theorems.hex_c7.hex_46.Thm_Kyprianou_Ch06_Bridges_sliceCoverRestrictUnivV2
-- name    : Kyprianou.Ch06.Bridges.sliceCoverRestrictUnivV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T18:31:23.654756+00:00
-- url     : https://prove2.me/theorems/c746092d-61ad-5934-942d-31d5f179992b
-- title:
--   Slice cover union is measurable with trivial restrict
-- statement:
--   The prior/middle/tail union is measurable and restricting to it is identity. Packages cover identity for Theorem 6.15 part 1.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Small cover-identity step reusing LINKED slice helpers.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.sliceCoverRestrictUnivV2
    (s t : NNReal) (hle : s ≤ t)
    (mu : Measure (NNReal × ExcursionMarkV2)) :
    (MeasurableSet ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∪
      {a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} ∪
      {a : NNReal × ExcursionMarkV2 | t < a.1}) ∧
      (mu.restrict ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∪
        {a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} ∪
        {a : NNReal × ExcursionMarkV2 | t < a.1}) = mu) ∧
      (mu.restrict Set.univ = mu)) := by sorry
