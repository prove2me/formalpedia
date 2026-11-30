-- Prove2me | Theorems.hex_be.hex_d6.Thm_Kyprianou_Ch05_zeroIndexEscapingOvershootNoWeakLimitV1
-- name    : Kyprianou.Ch05.zeroIndexEscapingOvershootNoWeakLimitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T19:14:01.517749+00:00
-- url     : https://prove2.me/theorems/bed6a070-f7b5-4409-812b-4fc529bbc2cd
-- title:
--   Escape of the second coordinate to infinity precludes a probability weak limit
-- statement:
--   Escape of the second coordinate to infinity precludes a probability weak limit
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.zeroIndexEscapingOvershootNoWeakLimitV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Real → Ω → Real × Real) (l : Filter Real) [NeBot l]
    (mu : Measure (Real × Real)) [IsProbabilityMeasure mu]
    (hM : ∀ᶠ x in l, AEMeasurable (Z x) P)
    (hW : ∀ f : Real × Real → Real, IsBoundedContinuousTest f →
      Tendsto (fun x => ∫ w, f (Z x w) ∂P) l (nhds (∫ z, f z ∂mu)))
    (hTail : ∀ M : Real, 0 < M →
      Tendsto (fun x => (P {w | (Z x w).2 ≤ M}).toReal) l (nhds 0)) : False := by sorry
