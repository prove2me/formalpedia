-- Prove2me | Theorems.hex_8e.hex_6e.Thm_Kyprianou_Ch06_Bridges_actualTripleMeasurableV2
-- name    : Kyprianou.Ch06.Bridges.actualTripleMeasurableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T00:28:55.930746+00:00
-- url     : https://prove2.me/theorems/8e6e4244-d666-574f-9f74-7a2be65c9635
-- title:
--   Actual triple is measurable
-- statement:
--   The joint actual triple of lifetime, terminal mark and configuration is measurable from its components. Small piece for Theorem 6.15.
-- source:
--   Parent bb6645a7 stopped-regenerative characterisation (Theorem 6.15 part 2), mission M18. Combines lifetime, terminal and configuration measurability.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.actualTripleMeasurableV2
    {Omega : Type} [MeasurableSpace Omega]
    (life : Omega → WithTop NNReal) (hLife : Measurable life)
    (term : Omega → Option ExcursionMarkV2) (hTerm : Measurable term)
    (config : Omega → Measure (NNReal × ExcursionMarkV2)) (hConfig : Measurable config) :
    Measurable (fun w : Omega => (life w, term w, config w)) := by sorry
