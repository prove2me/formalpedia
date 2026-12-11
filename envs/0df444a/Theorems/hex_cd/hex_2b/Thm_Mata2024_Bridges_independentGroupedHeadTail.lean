-- Prove2me | Theorems.hex_cd.hex_2b.Thm_Mata2024_Bridges_independentGroupedHeadTail
-- name    : Mata2024.Bridges.independentGroupedHeadTail
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:13:22.999186+00:00
-- url     : https://prove2.me/theorems/cd2bf268-ef3f-578b-9aa5-8279101eb82f
-- title:
--   Independent Grouped Head Tail
-- statement:
--   Independent Grouped Head Tail. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false

theorem Mata2024.Bridges.independentGroupedHeadTail {Ω U V A B C D : Type} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace V]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → U) (Y : Ω → V)
    (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y P)
    (f : U → A) (g : U → B) (u : V → C) (v : V → D)
    (hf : Measurable f) (hg : Measurable g) (hu : Measurable u) (hv : Measurable v)
    (h₁ : IndepFun (f ∘ X) (g ∘ X) P) (h₂ : IndepFun (u ∘ Y) (v ∘ Y) P) :
    P.map (fun ω => ((f (X ω),u (Y ω)),(g (X ω),v (Y ω)))) =
      ((P.map (f ∘ X)).prod (P.map (u ∘ Y))).prod
        ((P.map (g ∘ X)).prod (P.map (v ∘ Y))) := by sorry
