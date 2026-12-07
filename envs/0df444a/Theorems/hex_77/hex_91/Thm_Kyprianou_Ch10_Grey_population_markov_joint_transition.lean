-- Prove2me | Theorems.hex_77.hex_91.Thm_Kyprianou_Ch10_Grey_population_markov_joint_transition
-- name    : Kyprianou.Ch10.Grey.population_markov_joint_transition
-- status  : Open
-- author  : @WillR
-- created : 2026-12-06T14:17:47.249593+00:00
-- url     : https://prove2.me/theorems/7791d973-c639-525f-ac6b-4bbfa48d0159
-- title:
--   The actual two-time population law is the transition composition product
-- statement:
--   Identify the joint probability measure on rectangles by the Markov property, then use measurable sections for all Borel events.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.population_markov_joint_transition {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (x s t : Time)
    (A : Set (Mass × Mass)) (hA : MeasurableSet A) :
    Y.law x {w | (Y.process s w,Y.process (s+t) w) ∈ A} =
      ∫⁻ w, extendedTransition Y t (Y.process s w) (Prod.mk (Y.process s w) ⁻¹' A) ∂Y.law x := by sorry
