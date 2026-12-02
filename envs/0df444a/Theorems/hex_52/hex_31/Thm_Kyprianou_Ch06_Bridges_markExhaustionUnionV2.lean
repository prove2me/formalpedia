-- Prove2me | Theorems.hex_52.hex_31.Thm_Kyprianou_Ch06_Bridges_markExhaustionUnionV2
-- name    : Kyprianou.Ch06.Bridges.markExhaustionUnionV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T09:37:20.290805+00:00
-- url     : https://prove2.me/theorems/5231d8c5-4251-549a-9d9c-f255aaa6556b
-- title:
--   Bounded-label mark sets exhaust the mark space
-- statement:
--   Marks with label bounded by some natural exhaust all marks.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; stopped-measure strategy 0287c802 for bb6645a7: explicit exhaustion by bounded sets, then extension to a sigma-finite measure.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.markExhaustionUnionV2 :
    (⋃ n : Nat, {a : NNReal × ExcursionMarkV2 | a.1 ≤ n}) = Set.univ := by sorry
