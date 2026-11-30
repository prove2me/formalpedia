-- Prove2me | Theorems.hex_d2.hex_69.Thm_Kyprianou_Ch05_varyingIncreasingIntervalIntegralLimitV1
-- name    : Kyprianou.Ch05.varyingIncreasingIntervalIntegralLimitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:56:01.040527+00:00
-- url     : https://prove2.me/theorems/d269faae-fd4b-4004-b6fa-fb9091250520
-- title:
--   Variable integrands converging uniformly on a compact interval have convergent integrals
-- statement:
--   Variable integrands converging uniformly on a compact interval have convergent integrals
-- source:
--   Kyprianou (2006), Theorem 5.16

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.varyingIncreasingIntervalIntegralLimitV1 {I : Type} (l : Filter I) [l.IsCountablyGenerated] (M : I → Measure Real)
    (R : Measure Real) (a b : Real) (hab : a < b) (F : I → Real → Real)
    (g : Real → Real) (hg : Measurable g) (hc : ContinuousOn g (Icc a b))
    (hm : StrictMonoOn g (Icc a b)) (hn : 0 ≤ g a)
    (hF : ∀ᶠ i in l, Measurable (F i))
    (hfin : ∀ i, M i (Ioc a b) < ⊤) (hfinR : R (Ioc a b) < ⊤)
    (hlim : ∀ r ∈ Icc a b, Tendsto (fun i => (M i (Ioc r b)).toReal)
      l (nhds (R (Ioc r b)).toReal))
    (hu : ∀ e : Real, 0 < e → ∀ᶠ i in l, ∀ z ∈ Ioc a b, |F i z-g z| ≤ e) :
    Tendsto (fun i => ∫ z in Ioc a b, F i z ∂(M i)) l (nhds (∫ z in Ioc a b, g z ∂(R))) := by sorry
