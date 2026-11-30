-- Prove2me | Theorems.hex_d3.hex_1c.Thm_Kyprianou_Ch05_positiveQuadrantAtomWeakLimitV1
-- name    : Kyprianou.Ch05.positiveQuadrantAtomWeakLimitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T12:12:11.389193+00:00
-- url     : https://prove2.me/theorems/d31cc6ac-223c-5da2-97eb-6aec042da672
-- title:
--   Positive quadrant rectangles and origin atom determine weak convergence
-- statement:
--   Convergence of positive half-open rectangle masses and of the singleton origin mass implies weak convergence to a probability measure supported by their union.
-- source:
--   Kyprianou (2006), Theorem 5.7

import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.PiSystem
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.positiveQuadrantAtomWeakLimitV1
    {I : Type} (l : Filter I) [l.IsCountablyGenerated]
    (M : I → ProbabilityMeasure (Real × Real)) (R : ProbabilityMeasure (Real × Real))
    (hfull : (R : Measure (Real × Real))
      ((Ioi (0 : Real) ×ˢ Ioi (0 : Real)) ∪ {(0,0)})ᶜ = 0)
    (ha : Tendsto (fun i => M i {(0,0)}) l (nhds (R {(0,0)})))
    (hr : ∀ a A b B : Real, 0 < a → a < A → 0 < b → b < B →
      Tendsto (fun i => M i (Ioc a A ×ˢ Ioc b B)) l
        (nhds (R (Ioc a A ×ˢ Ioc b B)))) :
    Tendsto M l (nhds R) := by sorry
