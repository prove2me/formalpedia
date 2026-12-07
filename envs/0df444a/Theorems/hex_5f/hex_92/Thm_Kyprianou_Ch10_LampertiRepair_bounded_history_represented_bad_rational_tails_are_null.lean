-- Prove2me | Theorems.hex_5f.hex_92.Thm_Kyprianou_Ch10_LampertiRepair_bounded_history_represented_bad_rational_tails_are_null
-- name    : Kyprianou.Ch10.LampertiRepair.bounded_history_represented_bad_rational_tails_are_null
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T08:20:22.031955+00:00
-- url     : https://prove2.me/theorems/5f92732a-6ad3-5e37-a124-8cf385dd9f44
-- title:
--   For a bounded terminal-represented martingale, uniformly bad rational tails are null
-- statement:
--   Use positive and negative countable maximal inequalities relative to each integer observation, plus Markov’s inequality for the terminal error at that observation. Its L¹ error tends to zero.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Topology

theorem Kyprianou.Ch10.LampertiRepair.bounded_history_represented_bad_rational_tails_are_null
    {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration Time m) (W : Time → Ω → ℝ) (Z : Ω → ℝ)
    (hW : StronglyAdapted F W) (hI : ∀ a, Integrable (W a) P) (hZI : Integrable Z P)
    (hRep : ∀ t : Time, ∀ A : Set Ω, MeasurableSet[F t] A →
      (∫ w in A, W t w ∂P) = ∫ w in A, Z w ∂P)
    (hL1 : Tendsto (fun n : ℕ => ∫ w, |Z w - W n w| ∂P) atTop (𝓝 0))
    (C : ℝ) (hC : ∀ᵐ w ∂P, ∀ t, ‖W t w‖ ≤ C) (hZC : ∀ᵐ w ∂P, ‖Z w‖ ≤ C)
    (δ : ℝ) (hδ : 0 < δ) :
    P {w | ∀ N : ℕ, ∃ r : ℚ, (N : Time) ≤ Real.toNNReal (r : ℝ) ∧
        2*δ ≤ |W (Real.toNNReal (r : ℝ)) w - Z w|} = 0 := by sorry
