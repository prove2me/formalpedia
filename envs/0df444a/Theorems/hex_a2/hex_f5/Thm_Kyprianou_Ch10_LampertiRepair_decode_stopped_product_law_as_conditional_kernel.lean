-- Prove2me | Theorems.hex_a2.hex_f5.Thm_Kyprianou_Ch10_LampertiRepair_decode_stopped_product_law_as_conditional_kernel
-- name    : Kyprianou.Ch10.LampertiRepair.decode_stopped_product_law_as_conditional_kernel
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T12:45:20.216463+00:00
-- url     : https://prove2.me/theorems/a2f53292-63dc-52cd-82de-9722eb9ebc20
-- title:
--   The exact stopped product law gives the conditional population kernel
-- statement:
--   A measurable decoder and a product law give the conditional probabilities on every measured history event.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.decode_stopped_product_law_as_conditional_kernel {Ω S V U : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace V] [MeasurableSpace U]
    (P : Measure Ω) (Q : Measure V) [SFinite Q]
    (H : Ω → S) (W : Ω → V) (D : S × V → U)
    (hH : Measurable H) (hW : Measurable W) (hD : Measurable D)
    (hLaw : P.map (fun w => (H w,W w)) = (P.map H).prod Q)
    (A : Set S) (B : Set U) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    P ((H ⁻¹' A) ∩ {w | D (H w,W w) ∈ B}) =
      ∫⁻ w in H ⁻¹' A, Q {v | D (H w,v) ∈ B} ∂P := by sorry
