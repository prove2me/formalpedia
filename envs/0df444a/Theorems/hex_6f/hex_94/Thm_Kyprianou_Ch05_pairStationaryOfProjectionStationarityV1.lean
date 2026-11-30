-- Prove2me | Theorems.hex_6f.hex_94.Thm_Kyprianou_Ch05_pairStationaryOfProjectionStationarityV1
-- name    : Kyprianou.Ch05.pairStationaryOfProjectionStationarityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:29:21.278205+00:00
-- url     : https://prove2.me/theorems/6f94d43b-175e-4a48-bf36-958006c73b2e
-- title:
--   pairStationaryOfProjectionStationarityV1
-- statement:
--   Positive projected stationarity implies vector increment stationarity.
-- source:
--   Kyprianou (2006), Chapter 5, Exercises 5.2 and 5.4

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.pairStationaryOfProjectionStationarityV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : NNReal → Ω → ℝ) (hX : ∀ t, AEMeasurable (X t) P)
    (hY : ∀ t, AEMeasurable (Y t) P)
    (hmonoX : ∀ᵐ w ∂P, Monotone (fun t => X t w))
    (hmonoY : ∀ᵐ w ∂P, Monotone (fun t => Y t w))
    (hstat : ∀ (s t : NNReal) (a b : ℝ), 0 < a → 0 < b → ∀ u : ℝ,
      charFun ((P.map (fun w => (X (s+t) w-X s w,Y (s+t) w-Y s w))).map
        (fun z => a*z.1+b*z.2)) u =
      charFun ((P.map (fun w => (X t w,Y t w))).map (fun z => a*z.1+b*z.2)) u) :
    ∀ s t : NNReal, P.map (fun w => (X (s+t) w-X s w,Y (s+t) w-Y s w)) =
      P.map (fun w => (X t w,Y t w)) := by sorry
