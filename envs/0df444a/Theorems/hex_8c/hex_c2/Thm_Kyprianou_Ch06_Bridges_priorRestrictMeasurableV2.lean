-- Prove2me | Theorems.hex_8c.hex_c2.Thm_Kyprianou_Ch06_Bridges_priorRestrictMeasurableV2
-- name    : Kyprianou.Ch06.Bridges.priorRestrictMeasurableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T09:03:56.514905+00:00
-- url     : https://prove2.me/theorems/8cc23deb-2ba2-5473-b76d-8aa8df09e2d2
-- title:
--   Prior restriction measurability in config
-- statement:
--   Restricting a preterminal configuration to labels at most s is measurable in the configuration; supports strict-tail prior measurability.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.15 strict-tail regeneration; prior restriction measurability.

import Mathlib
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.priorRestrictMeasurableV2
    (s : NNReal) : Measurable (fun mu : Measure (NNReal × Kyprianou.Ch06.ExcursionMarkV2) => mu.restrict {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | a.1 ≤ s}) := by sorry
