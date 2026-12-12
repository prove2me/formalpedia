-- Prove2me | Theorems.hex_c1.hex_34.Thm_jointLawTransfersThroughCountableObservableSectionChoiceV9
-- name    : jointLawTransfersThroughCountableObservableSectionChoiceV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:49:09.521276+00:00
-- url     : https://prove2.me/theorems/c1349171-0aad-56d3-bcf0-ecf3c272d8ed
-- title:
--   Joint laws agree after a countably valued choice of observable section
-- statement:
--   Equality of joint laws on each selected observable section implies equality after choosing a section by a measurable countable-valued function of the shared observation.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set Filter Function
set_option autoImplicit false

theorem jointLawTransfersThroughCountableObservableSectionChoiceV9
    {Ω Ω' Z V I : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace Z] [MeasurableSpace V] [Countable I]
    (P : Measure Ω) (Q : Measure Ω')
    (X : Ω → Z) (Y : Ω' → Z) (hX : Measurable X) (hY : Measurable Y)
    (A : I → Ω → V) (B : I → Ω' → V) (hA : ∀ i, Measurable (A i))
    (hB : ∀ i, Measurable (B i))
    (r : Z → I) (hr : ∀ i, MeasurableSet {z | r z = i})
    (S : I → Set Z)
    (hPosP : ∀ᵐ w ∂P, X w ∈ S (r (X w)))
    (hPosQ : ∀ᵐ w ∂Q, Y w ∈ S (r (Y w)))
    (hLaw : ∀ i, Measure.map (fun w => (X w,A i w)) (P.restrict (X ⁻¹' S i)) =
      Measure.map (fun w => (Y w,B i w)) (Q.restrict (Y ⁻¹' S i))) :
    Measure.map (fun w => (X w,A (r (X w)) w)) P =
      Measure.map (fun w => (Y w,B (r (Y w)) w)) Q := by sorry
