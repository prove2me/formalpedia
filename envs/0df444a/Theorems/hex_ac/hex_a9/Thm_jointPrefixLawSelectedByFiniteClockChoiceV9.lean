-- Prove2me | Theorems.hex_ac.hex_a9.Thm_jointPrefixLawSelectedByFiniteClockChoiceV9
-- name    : jointPrefixLawSelectedByFiniteClockChoiceV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:55:20.319096+00:00
-- url     : https://prove2.me/theorems/aca92a8b-bd75-5ca6-a6e8-b253863b5157
-- title:
--   Select a surviving prefix using the observed clock
-- statement:
--   Joint prefix laws survive a finite-valued selection adapted to the measured clock.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set Filter Function
set_option autoImplicit false

theorem jointPrefixLawSelectedByFiniteClockChoiceV9
    {Ω Ω' E Z : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace E] [MeasurableSpace Z]
    (P : Measure Ω) (Q : Measure Ω')
    (L : Ω → WithTop NNReal) (L' : Ω' → WithTop NNReal)
    (X : Ω → Z) (X' : Ω' → Z)
    (N : Ω → Measure (NNReal × E)) (N' : Ω' → Measure (NNReal × E))
    (hL : Measurable L) (hL' : Measurable L') (hX : Measurable X) (hX' : Measurable X')
    (hN : Measurable N) (hN' : Measurable N')
    (hPpos : ∀ᵐ w ∂P, 0 < L w) (hQpos : ∀ᵐ w ∂Q, 0 < L' w)
    (r : WithTop NNReal → NNReal) (hr : Measurable r) (hFin : (Set.range r).Finite)
    (hBelow : ∀ l, 0 < l → (r l : WithTop NNReal) < l)
    (hPrefix : ∀ s : NNReal,
      Measure.map (fun w => ((L w,X w),(N w).restrict {a | a.1 ≤ s}))
        (P.restrict {w | (s : WithTop NNReal) < L w}) =
      Measure.map (fun w => ((L' w,X' w),(N' w).restrict {a | a.1 ≤ s}))
        (Q.restrict {w | (s : WithTop NNReal) < L' w})) :
    Measure.map (fun w => ((L w,X w),(N w).restrict {a | a.1 ≤ r (L w)})) P =
      Measure.map (fun w => ((L' w,X' w),(N' w).restrict {a | a.1 ≤ r (L' w)})) Q := by sorry
