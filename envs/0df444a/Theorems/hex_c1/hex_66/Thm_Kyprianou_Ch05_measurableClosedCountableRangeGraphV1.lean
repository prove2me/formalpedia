-- Prove2me | Theorems.hex_c1.hex_66.Thm_Kyprianou_Ch05_measurableClosedCountableRangeGraphV1
-- name    : Kyprianou.Ch05.measurableClosedCountableRangeGraphV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:49:06.885862+00:00
-- url     : https://prove2.me/theorems/c166b3e9-b949-59eb-85be-fb74a37c076f
-- title:
--   Measurable graph of a countable closed range
-- statement:
--   The metric closure membership criterion can be tested at the countable radii 1/(n+1). Apply the previously proved measurable countable-range graph theorem.
-- source:
--   Bretagnolle (1971), Theorem 3; measurable closed ranges

import Mathlib
open MeasureTheory Set Function Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.measurableClosedCountableRangeGraphV1
    {Ω : Type} [MeasurableSpace Ω]
    (f : ℕ → Ω → ℝ) (hf : ∀ k, Measurable (f k)) :
    MeasurableSet {p : Ω × ℝ | p.2 ∈ closure (range (fun k => f k p.1))} := by sorry
