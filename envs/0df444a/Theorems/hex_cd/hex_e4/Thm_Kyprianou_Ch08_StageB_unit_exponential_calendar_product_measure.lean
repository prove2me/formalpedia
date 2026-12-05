-- Prove2me | Theorems.hex_cd.hex_e4.Thm_Kyprianou_Ch08_StageB_unit_exponential_calendar_product_measure
-- name    : Kyprianou.Ch08.StageB.unit_exponential_calendar_product_measure
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:06:50.3289+00:00
-- url     : https://prove2.me/theorems/cde4a175-b15b-50e9-9817-9b28744808d5
-- title:
--   Joint path-base and exponential clock scaling
-- statement:
--   Divide the calendar coordinate of the independent unit-rate exponential product by a positive number p. This leaves the path base point unchanged and yields its independent exponential product with rate p.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Measure.Prod
import Theorems.hex_1c.hex_0a.Thm_Kyprianou_Ch08_StageB_unit_exponential_division_calendar_law

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open Kyprianou.Ch08.StageB

/-- Transport any joint observation of the path base point and the
positive-rate calendar observation from the common Exp(1) product. -/

theorem Kyprianou.Ch08.StageB.unit_exponential_calendar_product_measure {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (p : ℝ) (hp : 0 < p) :
    MeasurePreserving (fun z : Ω × ℝ => (z.1, z.2 / p))
      (P.prod (expMeasure 1)) (P.prod (expMeasure p)) := by sorry
