-- Prove2me | Theorems.hex_7f.hex_a9.Thm_Kyprianou_Ch10_Grey_population_conditional_first_moment
-- name    : Kyprianou.Ch10.Grey.population_conditional_first_moment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T12:36:54.504548+00:00
-- url     : https://prove2.me/theorems/7fa94d65-0d62-5c14-964f-460851b286e5
-- title:
--   The actual branching first moment conditional on the past
-- statement:
--   Identify the restricted future law as the transition kernel applied to the restricted current law. Integrate the exact first moment for each starting state, including zero and absorbing infinity.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.GiryMonad

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.population_conditional_first_moment {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hB : HasBranching Y) (hM : HasPathMarkov Y)
    (hT : HasIdentifiedMechanism Y T) (hk : T.killing = 0)
    (ρ : ℝ) (hρ : HasRightSlope (Mechanism.psi T) (ρ : EReal)) (hn : 0 ≤ ρ)
    (x s t : Time) (hx : 0 < x) (A : Set Ω) (hA : MeasurableSet[naturalPast Y s] A) :
    (∫ w in A, (Y.process (s+t) w).toReal ∂Y.law x) =
      Real.exp (-ρ*(t : ℝ)) * ∫ w in A, (Y.process s w).toReal ∂Y.law x := by sorry
