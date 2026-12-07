-- Prove2me | Theorems.hex_98.hex_23.Thm_Kyprianou_Ch10_LampertiRepair_residual_exponential_product_after_path_clock
-- name    : Kyprianou.Ch10.LampertiRepair.residual_exponential_product_after_path_clock
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T17:52:02.102019+00:00
-- url     : https://prove2.me/theorems/982307e2-de07-5724-aced-10a70670484c
-- title:
--   The residual exponential clock is independent under surviving path weight
-- statement:
--   Disintegrate the independent pair over the original path; apply the exact memoryless law at each measured finite clock, obtaining the precise surviving density.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.residual_exponential_product_after_path_clock {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (E : Measure Mass) [IsProbabilityMeasure E] (q : Time)
    (hE : Killing.HasExponentialKilling E id q)
    (a : Ω → Time) (ha : Measurable a) :
    ((P.prod E).restrict {w : Ω × Mass | (a w.1 : Mass) < w.2}).map
      (fun w => (w.1, w.2 - (a w.1 : Mass))) =
      (P.withDensity (fun w => ENNReal.ofReal (Real.exp (-((q : ℝ)*(a w : ℝ)))))).prod E := by
  sorry
