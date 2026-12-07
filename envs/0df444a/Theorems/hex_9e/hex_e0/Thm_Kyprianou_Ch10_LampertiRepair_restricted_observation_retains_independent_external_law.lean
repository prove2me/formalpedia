-- Prove2me | Theorems.hex_9e.hex_e0.Thm_Kyprianou_Ch10_LampertiRepair_restricted_observation_retains_independent_external_law
-- name    : Kyprianou.Ch10.LampertiRepair.restricted_observation_retains_independent_external_law
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T12:28:16.936462+00:00
-- url     : https://prove2.me/theorems/9ee041e8-cea6-5ac8-90fd-1b9dbab7ce25
-- title:
--   Restriction to a raw-history event retains the independent external law
-- statement:
--   Tests on rectangles show an event observable from the raw process changes only the raw marginal.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory ProbabilityTheory Set
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.restricted_observation_retains_independent_external_law {Ω A K : Type*} (N : MeasurableSpace Ω) [m : MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace K]
    (P : Measure Ω) [IsProbabilityMeasure P] (hN : N ≤ m)
    (D : Set Ω) (G : Ω → A) (kill : Ω → K)
    (hD : MeasurableSet[N] D) (hG : Measurable[N] G) (hk : Measurable kill)
    (hi : Indep N (MeasurableSpace.comap kill inferInstance) P) :
    (P.restrict D).map (fun w => (G w,kill w)) =
      ((P.restrict D).map G).prod (P.map kill) := by sorry
