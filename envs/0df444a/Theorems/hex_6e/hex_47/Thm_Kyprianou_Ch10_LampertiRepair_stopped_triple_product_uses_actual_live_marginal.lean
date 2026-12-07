-- Prove2me | Theorems.hex_6e.hex_47.Thm_Kyprianou_Ch10_LampertiRepair_stopped_triple_product_uses_actual_live_marginal
-- name    : Kyprianou.Ch10.LampertiRepair.stopped_triple_product_uses_actual_live_marginal
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T17:48:31.397287+00:00
-- url     : https://prove2.me/theorems/6e474f03-a5c6-5119-99fd-1da6ece4524d
-- title:
--   The stopped triple product uses the actual live marginal
-- statement:
--   Identify the stopped-history marginal by pushing the joint law along the observed projection, then express the future factor over that marginal.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.stopped_triple_product_uses_actual_live_marginal {Ω S V U : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace V] [MeasurableSpace U]
    (P : Measure Ω) [IsFiniteMeasure P] (M : Measure S)
    (Q : Measure V) [IsProbabilityMeasure Q] (E : Measure U) [IsProbabilityMeasure E]
    (H : Ω → S) (W : Ω → V) (K : Ω → U)
    (hH : Measurable H) (hW : Measurable W) (hK : Measurable K)
    (hLaw : P.map (fun w => ((H w,W w),K w)) = ((M.prod Q).prod E)) :
    P.map (fun w => (H w,(W w,K w))) = (P.map H).prod (Q.prod E) := by
  sorry
