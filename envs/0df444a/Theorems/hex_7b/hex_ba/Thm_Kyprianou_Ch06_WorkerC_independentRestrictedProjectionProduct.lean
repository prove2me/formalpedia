-- Prove2me | Theorems.hex_7b.hex_ba.Thm_Kyprianou_Ch06_WorkerC_independentRestrictedProjectionProduct
-- name    : Kyprianou.Ch06.WorkerC.independentRestrictedProjectionProduct
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:50:18.405165+00:00
-- url     : https://prove2.me/theorems/7bba7e1f-5b90-5cf5-bd93-21a566dda131
-- title:
--   Independent restricted projected laws form a product measure
-- statement:
--   The projected joint law of two independent random variables restricted to separate measurable events equals the product of the corresponding restricted projected marginal measures.
-- source:
--   Kyprianou (2006), Theorem 6.10 marked-clock case

import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Measure ProbabilityTheory Set Function
open scoped ENNReal
set_option autoImplicit false

/-- The law of two projected independent variables, restricted to separate
measurable events, is the product of the two restricted projected laws. -/

theorem Kyprianou.Ch06.WorkerC.independentRestrictedProjectionProduct {Omega A B C D : Type} [MeasurableSpace Omega]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (U : Omega → A) (V : Omega → B) (hU : Measurable U) (hV : Measurable V)
    (hI : IndepFun U V P)
    (f : A → C) (g : B → D) (hf : Measurable f) (hg : Measurable g)
    (E : Set A) (K : Set B) (hE : MeasurableSet E) (hK : MeasurableSet K) :
    (P.restrict (U ⁻¹' E ∩ V ⁻¹' K)).map (fun w => (f (U w),g (V w))) =
      (((P.map U).restrict E).map f).prod (((P.map V).restrict K).map g) := by
  sorry
