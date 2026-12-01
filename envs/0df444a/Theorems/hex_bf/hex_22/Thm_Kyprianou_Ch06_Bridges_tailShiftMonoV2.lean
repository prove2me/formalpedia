-- Prove2me | Theorems.hex_bf.hex_22.Thm_Kyprianou_Ch06_Bridges_tailShiftMonoV2
-- name    : Kyprianou.Ch06.Bridges.tailShiftMonoV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T01:58:42.912447+00:00
-- url     : https://prove2.me/theorems/bf220f33-0d82-50e6-b57c-91df16720609
-- title:
--   Tail label sets shrink with larger cut
-- statement:
--   Raising the strict-tail cut can only remove labels; supports tail filtration nesting for strict-tail regeneration.
-- source:
--   Supports e7998f18 tail nesting.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailShiftMonoV2
    (s s2 : NNReal) (h : s ≤ s2) :
    {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | s2 < a.1} ⊆ {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | s < a.1} := by sorry
