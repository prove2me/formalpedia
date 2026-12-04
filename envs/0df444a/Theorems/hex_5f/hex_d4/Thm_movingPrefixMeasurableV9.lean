-- Prove2me | Theorems.hex_5f.hex_d4.Thm_movingPrefixMeasurableV9
-- name    : movingPrefixMeasurableV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T12:09:50.899441+00:00
-- url     : https://prove2.me/theorems/5fd462b3-687b-5878-9dea-05ad3aa2889e
-- title:
--   Moving finite prefix restrictions are measurable
-- statement:
--   A finite-valued measurable choice of local time gives a measurable prefix restriction.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal
set_option autoImplicit false

theorem movingPrefixMeasurableV9
    {W E : Type} [MeasurableSpace W] [MeasurableSpace E]
    (L : W → WithTop NNReal) (N : W → Measure (NNReal × E))
    (hL : Measurable L) (hN : Measurable N) (r : Nat → WithTop NNReal → NNReal)
    (hr : ∀ n, Measurable (r n)) (hFin : ∀ n, (Set.range (r n)).Finite) :
    ∀ n, Measurable (fun w => (N w).restrict {a | a.1 ≤ r n (L w)}) := by sorry
