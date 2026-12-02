-- Prove2me | Theorems.hex_92.hex_83.Thm_Kyprianou_Ch06_Bridges_priorUnionMiddleEqV2
-- name    : Kyprianou.Ch06.Bridges.priorUnionMiddleEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T18:42:47.241859+00:00
-- url     : https://prove2.me/theorems/9283d206-13b5-5866-8248-7f2fa41f97ba
-- title:
--   Prior plus middle equals prior-to-t
-- statement:
--   Prior plus middle slice equals prior-to-t with measurability. For Theorem 6.15 part 1 restrict splitting.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Small union step reusing LINKED helpers.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorUnionMiddleEqV2
    (s t : NNReal) (hle : s ≤ t) :
    (({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∪
      {a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} =
      {a : NNReal × ExcursionMarkV2 | a.1 ≤ t}) ∧
      (MeasurableSet ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∪
        {a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t}) ∧
      MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ t})) := by sorry
