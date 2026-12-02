-- Prove2me | Theorems.hex_5b.hex_d7.Thm_Kyprianou_Ch06_Bridges_tailMapRestrictSplitPosEqV2
-- name    : Kyprianou.Ch06.Bridges.tailMapRestrictSplitPosEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T23:03:00.546792+00:00
-- url     : https://prove2.me/theorems/5bd71b28-4151-5ccf-97b4-19fe1203f957
-- title:
--   Shifted tail mass sees only the positive part
-- statement:
--   The shifted tail mass of an event equals the mass of its positive part: on the tail every shifted label is positive, so intersecting with the positive fiber changes nothing under the tail restriction.
-- source:
--   Kyprianou (2006), Theorem 6.15; strict-tail regeneration part 1 plan 793778fa. Positive-part identification for the shifted tail.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailMapRestrictSplitPosEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (T : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet T → ((((mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2))) T) = (((mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2))) (T ∩ {b : NNReal × ExcursionMarkV2 | 0 < b.1}))) := by sorry
