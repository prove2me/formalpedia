-- Prove2me | Theorems.hex_8e.hex_ae.Thm_Kyprianou_Ch10_LampertiRepair_stopped_readout_product_from_event_factors
-- name    : Kyprianou.Ch10.LampertiRepair.stopped_readout_product_from_event_factors
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T12:33:42.565989+00:00
-- url     : https://prove2.me/theorems/8eae0886-1009-4d46-baa9-47c04cd84449
-- title:
--   Observed stopped-event factors identify the joint stopped readout law
-- statement:
--   Rectangle tests give the product of the original restricted stopped history and the unchanged future law.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Set
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.stopped_readout_product_from_event_factors {Ω S V : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace V]
    (P : Measure Ω) [IsFiniteMeasure P] (Q : Measure V) [IsProbabilityMeasure Q]
    (D : Set Ω) (H : Ω → S) (W : Ω → V)
    (hH : Measurable H) (hW : Measurable W)
    (hE : ∀ (A : Set S) (B : Set V), MeasurableSet A → MeasurableSet B →
      P (((H ⁻¹' A) ∩ D) ∩ W ⁻¹' B) = P ((H ⁻¹' A) ∩ D) * Q B) :
    (P.restrict D).map (fun w => (H w,W w)) =
      ((P.restrict D).map H).prod Q := by sorry
