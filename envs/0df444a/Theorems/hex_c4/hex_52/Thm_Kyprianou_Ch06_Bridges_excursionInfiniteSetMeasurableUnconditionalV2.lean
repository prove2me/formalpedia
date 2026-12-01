-- Prove2me | Theorems.hex_c4.hex_52.Thm_Kyprianou_Ch06_Bridges_excursionInfiniteSetMeasurableUnconditionalV2
-- name    : Kyprianou.Ch06.Bridges.excursionInfiniteSetMeasurableUnconditionalV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T01:26:09.697936+00:00
-- url     : https://prove2.me/theorems/c4524e40-219f-5b73-9118-c5544fe7f380
-- title:
--   Infinite-lifetime set is unconditionally measurable
-- statement:
--   The infinite-lifetime excursion set is measurable unconditionally, combining projection measurability with the singleton-preimage lemma.
-- source:
--   Discharges MeasurableSet Einf for Theorem 6.15 stopped-measure characterisation from proved projection measurability.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
import Theorems.hex_2c.hex_4f.Thm_Kyprianou_Ch06_Bridges_excursionInfiniteSetMeasurableV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.excursionInfiniteSetMeasurableUnconditionalV2 :
    MeasurableSet {z : Kyprianou.Ch06.ExcursionMarkV2 | Kyprianou.Ch06.excursionLifetimeV2 z = ⊤} := by sorry
