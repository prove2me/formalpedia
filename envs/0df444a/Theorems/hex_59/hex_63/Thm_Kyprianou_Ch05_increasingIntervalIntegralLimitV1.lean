-- Prove2me | Theorems.hex_59.hex_63.Thm_Kyprianou_Ch05_increasingIntervalIntegralLimitV1
-- name    : Kyprianou.Ch05.increasingIntervalIntegralLimitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:53:33.100918+00:00
-- url     : https://prove2.me/theorems/596364df-3bbc-4599-b138-5b9e269d6651
-- title:
--   Interval mass convergence implies convergence of bounded increasing test integrals
-- statement:
--   Interval mass convergence implies convergence of bounded increasing test integrals
-- source:
--   Kyprianou (2006), Theorem 5.16

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.increasingIntervalIntegralLimitV1 {I : Type} (l : Filter I) [l.IsCountablyGenerated]
    (M : I → Measure Real) (R : Measure Real) (a b : Real) (hab : a < b)
    (g : Real → Real) (hg : Measurable g) (hc : ContinuousOn g (Icc a b))
    (hm : StrictMonoOn g (Icc a b)) (hn : 0 ≤ g a)
    (hfin : ∀ i, M i (Ioc a b) < ⊤) (hfinR : R (Ioc a b) < ⊤)
    (hlim : ∀ r ∈ Icc a b, Tendsto (fun i => (M i (Ioc r b)).toReal)
      l (nhds (R (Ioc r b)).toReal)) :
    Tendsto (fun i => ∫ z in Ioc a b, g z ∂(M i)) l (nhds (∫ z in Ioc a b, g z ∂(R))) := by sorry
