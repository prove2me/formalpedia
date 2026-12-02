-- Prove2me | Theorems.hex_84.hex_2f.Thm_Kyprianou_Ch06_Bridges_priorConfigRestrictMeasurableCompV2
-- name    : Kyprianou.Ch06.Bridges.priorConfigRestrictMeasurableCompV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T09:07:15.55187+00:00
-- url     : https://prove2.me/theorems/842f5d69-a24c-5feb-8b70-1a9567e1f782
-- title:
--   Prior config restriction composition measurability
-- statement:
--   Composing a measurable configuration with prior restriction preserves measurability; supports e799 prior in omega.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.15 strict-tail regeneration; prior composition measurability.

import Mathlib
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.priorConfigRestrictMeasurableCompV2
    (O : Type) [MeasurableSpace O] (cfg : O → Measure (NNReal × Kyprianou.Ch06.ExcursionMarkV2)) (hcfg : Measurable cfg) (s : NNReal) : Measurable (fun w : O => (cfg w).restrict {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | a.1 ≤ s}) := by sorry
