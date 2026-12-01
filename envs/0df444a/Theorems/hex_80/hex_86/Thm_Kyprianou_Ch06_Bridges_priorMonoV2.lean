-- Prove2me | Theorems.hex_80.hex_86.Thm_Kyprianou_Ch06_Bridges_priorMonoV2
-- name    : Kyprianou.Ch06.Bridges.priorMonoV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:07:25.470714+00:00
-- url     : https://prove2.me/theorems/8086db61-bac9-5d8a-95ba-5288a244b765
-- title:
--   Prior label sets grow with cut
-- statement:
--   Prior label sets are monotone in the cut level for strict-tail regeneration nesting.
-- source:
--   Supports Theorem 6.15 prior nesting from order transitivity.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.priorMonoV2 (s s2 : NNReal) (h : s ≤ s2) : {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | a.1 ≤ s} ⊆ {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | a.1 ≤ s2} := by sorry
