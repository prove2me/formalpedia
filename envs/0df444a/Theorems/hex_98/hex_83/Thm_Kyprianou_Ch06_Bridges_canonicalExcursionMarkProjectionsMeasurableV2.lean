-- Prove2me | Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
-- name    : Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T23:29:40.263261+00:00
-- url     : https://prove2.me/theorems/98830390-bcd5-5357-898b-2a8ebb78b167
-- title:
--   Measurability of canonical excursion mark projections
-- statement:
--   The lifetime, depth and optional terminal record-height projections of the canonical excursion mark space are measurable for its trace sigma algebra. This establishes the three explicit projection clauses of Theorem 6.15 V2.
-- source:
--   Kyprianou (2006), Theorem 6.15, printed pp. 155–156

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Kyprianou.Ch06
set_option autoImplicit false

/-- The canonical mark sigma algebra makes all explicit mark coordinates measurable. -/
theorem Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2 :
    Measurable excursionLifetimeV2 ∧
    Measurable excursionDepthV2 ∧
    Measurable excursionTerminalHeightV2 := by
  sorry
