-- Prove2me | Theorems.hex_79.hex_6c.Thm_Kyprianou_Ch06_Bridges_tailConfigComposeMeasurableV2
-- name    : Kyprianou.Ch06.Bridges.tailConfigComposeMeasurableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T00:17:13.918383+00:00
-- url     : https://prove2.me/theorems/796c78f6-2834-593c-94b6-e140164db102
-- title:
--   Tail configuration composition is measurable
-- statement:
--   If the excursion configuration is measurable, the shifted tail configuration is measurable, by composing the proved tail shifted restrict map with config. Isolates tail composition for Theorem 6.15 part 1.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Small composition step using proved e9d7913d; prior/tail factorization and final assembly remain in parent. Fix parentheses for restrict-map parsing.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_e9.hex_d7.Thm_Kyprianou_Ch06_Bridges_tailShiftedRestrictMapMeasurableV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailConfigComposeMeasurableV2
    {Omega : Type} [MeasurableSpace Omega]
    (config : Omega → Measure (NNReal × ExcursionMarkV2)) (hConfig : Measurable config)
    (s : NNReal) :
    Measurable (fun w : Omega => ((config w).restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2))) := by sorry
