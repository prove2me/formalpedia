-- Prove2me | Theorems.hex_c7.hex_4d.Thm_Kyprianou_Ch06_Bridges_tailConfigShiftRestrictMeasurableCompV2
-- name    : Kyprianou.Ch06.Bridges.tailConfigShiftRestrictMeasurableCompV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T09:07:15.453515+00:00
-- url     : https://prove2.me/theorems/c74da289-2e1e-54fa-8731-42d3659e6f74
-- title:
--   Tail shifted restriction composition measurability
-- statement:
--   Composing a measurable configuration with tail restriction and label shift preserves measurability; supports e799 tail in omega.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.15 strict-tail regeneration; tail composition measurability.

import Mathlib
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailConfigShiftRestrictMeasurableCompV2
    (O : Type) [MeasurableSpace O] (cfg : O → Measure (NNReal × Kyprianou.Ch06.ExcursionMarkV2)) (hcfg : Measurable cfg) (s : NNReal) : Measurable (fun w : O => ((cfg w).restrict {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | s < a.1}).map (fun a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 => (a.1 - s, a.2))) := by sorry
