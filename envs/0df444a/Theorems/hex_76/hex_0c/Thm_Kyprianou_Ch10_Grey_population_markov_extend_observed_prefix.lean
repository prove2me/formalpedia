-- Prove2me | Theorems.hex_76.hex_0c.Thm_Kyprianou_Ch10_Grey_population_markov_extend_observed_prefix
-- name    : Kyprianou.Ch10.Grey.population_markov_extend_observed_prefix
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T23:09:07.439335+00:00
-- url     : https://prove2.me/theorems/760c406f-bc98-5f7d-9310-5375ce43c010
-- title:
--   A Markov transition kernel appends the next observation to a population prefix
-- statement:
--   Test on measurable rectangles in the product of observed history and the next state. The conditional Markov formula determines the product measure when the present state is a measurable function of the prefix.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.population_markov_extend_observed_prefix {Ω A : Type} [m : MeasurableSpace Ω] [MeasurableSpace A]
    (Y : CSBPRaw Ω) (hB : HasBranching Y) (hM : HasPathMarkov Y)
    (x s t : Time) (F : Ω → A) (f : A → Mass)
    (hF : @Measurable Ω A (naturalPast Y s) inferInstance F)
    (hf : Measurable f) (he : ∀ w, Y.process s w = f (F w)) :
    ∃ K : Kernel A Mass, (∀ a, K a = extendedTransition Y t (f a)) ∧
      (Y.law x).map (fun w => (F w,Y.process (s+t) w)) =
        (Y.law x).map F ⊗ₘ K := by sorry
