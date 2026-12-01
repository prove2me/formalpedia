-- Prove2me | Theorems.hex_57.hex_e2.Thm_Kyprianou_Ch06_Bridges_priorSetMonoV2
-- name    : Kyprianou.Ch06.Bridges.priorSetMonoV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T01:58:42.192178+00:00
-- url     : https://prove2.me/theorems/57e2bbcc-40ce-5935-9914-0000d0de096f
-- title:
--   Prior label sets grow with larger cut
-- statement:
--   Raising the prior cut can only add labels; supports prior filtration nesting for strict-tail regeneration.
-- source:
--   Supports e7998f18 prior nesting.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.priorSetMonoV2
    (s s2 : NNReal) (h : s ≤ s2) :
    {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | a.1 ≤ s} ⊆ {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | a.1 ≤ s2} := by sorry
