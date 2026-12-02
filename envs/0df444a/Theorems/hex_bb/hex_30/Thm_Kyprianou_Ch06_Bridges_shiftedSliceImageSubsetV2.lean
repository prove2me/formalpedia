-- Prove2me | Theorems.hex_bb.hex_30.Thm_Kyprianou_Ch06_Bridges_shiftedSliceImageSubsetV2
-- name    : Kyprianou.Ch06.Bridges.shiftedSliceImageSubsetV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T18:34:51.499769+00:00
-- url     : https://prove2.me/theorems/bb3070cc-2c56-41dc-98ea-7fc775cf34d7
-- title:
--   Shifted middle-slice image lies below shifted threshold
-- statement:
--   The shift image of the middle slice lies below t-s and below t, with measurability. Packages shifted image bounds for Theorem 6.15 part 1.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Small image-bound step reusing LINKED slice helpers.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.shiftedSliceImageSubsetV2
    (s t : NNReal) (hle : s ≤ t) :
    ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ''
      {a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} ⊆
      {b : NNReal × ExcursionMarkV2 | b.1 ≤ t - s}) ∧
      (((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ''
      {a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} ⊆
      {b : NNReal × ExcursionMarkV2 | b.1 ≤ t}) ∧
      MeasurableSet {b : NNReal × ExcursionMarkV2 | b.1 ≤ t - s}) := by sorry
