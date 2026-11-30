-- Prove2me | Theorems.hex_d9.hex_38.Thm_Kyprianou_Ch05_oneIndexConcentratingPassageWeakLimitDiracV1
-- name    : Kyprianou.Ch05.oneIndexConcentratingPassageWeakLimitDiracV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T19:13:45.673967+00:00
-- url     : https://prove2.me/theorems/d9383cbb-c26f-4bb0-850b-dd1f3424687c
-- title:
--   Concentration of the two coordinates at one and zero forces a Dirac weak limit
-- statement:
--   Concentration of the two coordinates at one and zero forces a Dirac weak limit
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.oneIndexConcentratingPassageWeakLimitDiracV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Real → Ω → Real × Real) (l : Filter Real) [NeBot l]
    (mu : Measure (Real × Real)) [IsProbabilityMeasure mu]
    (hM : ∀ᶠ x in l, AEMeasurable (Z x) P)
    (hNonneg : ∀ᶠ x in l, ∀ᵐ w ∂P, 0 ≤ (Z x w).2)
    (hW : ∀ f : Real × Real → Real, IsBoundedContinuousTest f →
      Tendsto (fun x => ∫ w, f (Z x w) ∂P) l (nhds (∫ z, f z ∂mu)))
    (hTail : ∀ e : Real, 0 < e →
      Tendsto (fun x => (P {w | |(Z x w).1-1| > e ∨ (Z x w).2 > e}).toReal)
        l (nhds 0)) : mu = Measure.dirac (1,0) := by sorry
