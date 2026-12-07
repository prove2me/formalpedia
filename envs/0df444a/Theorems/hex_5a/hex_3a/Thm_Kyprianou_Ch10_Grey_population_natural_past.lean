-- Prove2me | Theorems.hex_5a.hex_3a.Thm_Kyprianou_Ch10_Grey_population_natural_past
-- name    : Kyprianou.Ch10.Grey.population_natural_past
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T10:57:47.645294+00:00
-- url     : https://prove2.me/theorems/5a3a6685-1844-58ba-a47e-18e4b849a6fb
-- title:
--   The original population natural history is increasing
-- statement:
--   The restriction from a later history to an earlier history is measurable, and every coordinate at or before observation is measurable in that history.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.population_natural_past {Ω : Type*} [m : MeasurableSpace Ω] (Y : CSBPRaw Ω) :
    Monotone (naturalPast Y) ∧
    (∀ t, naturalPast Y t ≤ m) ∧
    ∀ r t : Time, r ≤ t → @Measurable Ω Mass (naturalPast Y t) inferInstance (Y.process r) := by sorry
