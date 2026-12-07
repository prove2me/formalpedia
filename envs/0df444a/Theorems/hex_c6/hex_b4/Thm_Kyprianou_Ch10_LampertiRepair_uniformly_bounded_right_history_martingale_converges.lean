-- Prove2me | Theorems.hex_c6.hex_b4.Thm_Kyprianou_Ch10_LampertiRepair_uniformly_bounded_right_history_martingale_converges
-- name    : Kyprianou.Ch10.LampertiRepair.uniformly_bounded_right_history_martingale_converges
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T08:27:05.248777+00:00
-- url     : https://prove2.me/theorems/c6b41da2-cffd-5a5c-8ec4-4e0d7d2ae4b4
-- title:
--   A uniformly bounded martingale with right-continuous paths converges along all real time
-- statement:
--   Apply the integer terminal representation and the countable maximal bound to rational tail observations. Almost-sure right continuity transfers the uniform rational tail control to real time.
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

theorem Kyprianou.Ch10.LampertiRepair.uniformly_bounded_right_history_martingale_converges
    {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration Time m) (W : Time → Ω → ℝ)
    (hW : StronglyAdapted F W) (hI : ∀ a, Integrable (W a) P)
    (hPast : ∀ a b : Time, a ≤ b → ∀ A : Set Ω, MeasurableSet[F a] A →
      (∫ w in A, W a w ∂P) = ∫ w in A, W b w ∂P)
    (hR : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun s => W s w) (Ici t) t)
    (C : ℝ) (hC : 0 ≤ C) (hBound : ∀ᵐ w ∂P, ∀ t : Time, ‖W t w‖ ≤ C) :
    ∀ᵐ w ∂P, ∃ l : ℝ, Tendsto (fun t : Time => W t w) atTop (𝓝 l) := by sorry
