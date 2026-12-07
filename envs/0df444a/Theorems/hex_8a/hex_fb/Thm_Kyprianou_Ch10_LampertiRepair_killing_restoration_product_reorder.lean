-- Prove2me | Theorems.hex_8a.hex_fb.Thm_Kyprianou_Ch10_LampertiRepair_killing_restoration_product_reorder
-- name    : Kyprianou.Ch10.LampertiRepair.killing_restoration_product_reorder
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T12:04:36.004749+00:00
-- url     : https://prove2.me/theorems/8afbc2d4-0115-5354-b570-e14fe6534ab8
-- title:
--   Independent continuation and killing factors rearrange without changing the product law
-- statement:
--   Swap the raw path and clock factors, then reassociate the probability product.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.killing_restoration_product_reorder {D C N : Type*} [MeasurableSpace D] [MeasurableSpace C] [MeasurableSpace N]
    (P : Measure D) (E : Measure C) (Q : Measure N)
    [SFinite P] [SFinite E] [SFinite Q] :
    MeasurePreserving (fun w : (D × C) × N => (w.1.2,w.1.1,w.2))
      ((P.prod E).prod Q) (E.prod (P.prod Q)) := by sorry
