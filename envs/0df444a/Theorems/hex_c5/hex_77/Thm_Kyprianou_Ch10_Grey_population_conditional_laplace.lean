-- Prove2me | Theorems.hex_c5.hex_77.Thm_Kyprianou_Ch10_Grey_population_conditional_laplace
-- name    : Kyprianou.Ch10.Grey.population_conditional_laplace
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T15:52:03.596319+00:00
-- url     : https://prove2.me/theorems/c577156b-7f41-5b76-8c6e-85965b02475c
-- title:
--   The population transition has the exact conditional Laplace cumulant
-- statement:
--   Use the actual Markov restricted law and its kernel, including the infinite state.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.GiryMonad

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.population_conditional_laplace {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (u : ℝ → Time → ℝ)
    (hL : ∀ z t q : Time, laplace Y z t q = expNegMass (u t q).toNNReal (z : Mass))
    (x s t q : Time) (A : Set Ω) (hA : MeasurableSet[naturalPast Y s] A) :
    (∫⁻ w in A, expNegMass q (Y.process (s+t) w) ∂Y.law x) =
      ∫⁻ w in A, expNegMass (u t q).toNNReal (Y.process s w) ∂Y.law x := by sorry
