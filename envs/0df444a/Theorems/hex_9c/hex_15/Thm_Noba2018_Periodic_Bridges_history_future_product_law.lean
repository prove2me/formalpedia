-- Prove2me | Theorems.hex_9c.hex_15.Thm_Noba2018_Periodic_Bridges_history_future_product_law
-- name    : Noba2018.Periodic.Bridges.history_future_product_law
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:11:25.723475+00:00
-- url     : https://prove2.me/theorems/9c1539de-aac6-5d97-8da2-921f53c71c48
-- title:
--   Product law from restricted future laws
-- statement:
--   Restricted future laws on events of the history imply factorisation of the history–future joint law.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.history_future_product_law {Ω H E : Type*} [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace E]
    (P : Measure Ω) [IsFiniteMeasure P] (ν : Measure E) [IsFiniteMeasure ν]
    (h : Ω → H) (Y : Ω → E) (hh : Measurable h) (hmY : Measurable Y)
    (hRegen : ∀ B : Set H, MeasurableSet B →
      (P.restrict (h ⁻¹' B)).map Y = P (h ⁻¹' B) • ν) :
    P.map (fun w => (h w,Y w)) = (P.map h).prod ν := by sorry
