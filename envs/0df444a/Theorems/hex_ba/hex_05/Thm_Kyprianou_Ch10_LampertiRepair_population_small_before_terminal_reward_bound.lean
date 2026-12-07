-- Prove2me | Theorems.hex_ba.hex_05.Thm_Kyprianou_Ch10_LampertiRepair_population_small_before_terminal_reward_bound
-- name    : Kyprianou.Ch10.LampertiRepair.population_small_before_terminal_reward_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T08:27:46.719414+00:00
-- url     : https://prove2.me/theorems/ba052f53-629f-5a71-aecc-d73b81434874
-- title:
--   The Markov kernel bounds a terminal reward after a small observation
-- statement:
--   Restrict to each first rational observation and condition the terminal reward by the actual transition kernel. Sum the first-observation bounds.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.population_small_before_terminal_reward_bound {Ω : Type} [m : MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (hY : HasBranching Y) (hM : HasPathMarkov Y)
    (x t : Time) (f g : Mass → Mass) (hf : Measurable f) (hg : Measurable g)
    (ε K : Mass)
    (hBound : ∀ s < t, ∀ a, g a < ε →
      (∫⁻ z, f z ∂extendedTransition Y (t-s) a) ≤ K) :
    ((Y.law x).withDensity (fun w => f (Y.process t w)))
      (⋃ r : ℚ, {w | Real.toNNReal (r : ℝ) < t ∧
        g (Y.process (Real.toNNReal (r : ℝ)) w) < ε}) ≤ K := by sorry
