-- Prove2me | Theorems.hex_d9.hex_93.Thm_Kyprianou_Ch10_LampertiRepair_uniformly_bounded_clamped_martingale_limit_preserves_mean
-- name    : Kyprianou.Ch10.LampertiRepair.uniformly_bounded_clamped_martingale_limit_preserves_mean
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T13:26:00.382516+00:00
-- url     : https://prove2.me/theorems/d993b1f6-d570-5c8d-b1e2-cc98aba67bb0
-- title:
--   A bounded clamped martingale limit preserves the original expectation
-- statement:
--   The clamped version has constant mean, and dominated convergence transfers this mean to its pathwise limit.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Martingale.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.uniformly_bounded_clamped_martingale_limit_preserves_mean {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration Time m) (M W : Time → Ω → ℝ) (θ : Ω → Mass)
    (hW : StronglyAdapted F W)
    (hPast : ∀ a b : Time, a ≤ b →
      (∫ w, W a w ∂P) = ∫ w, W b w ∂P)
    (hEq : ∀ᵐ w ∂P, ∀ t : Time, W t w = M (min (t : Mass) (θ w)).toNNReal w)
    (C : ℝ) (hBound : ∀ᵐ w ∂P, ∀ t : Time, (t : Mass) ≤ θ w → ‖M t w‖ ≤ C)
    (Q : Ω → ℝ)
    (hLim : ∀ᵐ w ∂P, Tendsto (fun t : Time => M (min (t : Mass) (θ w)).toNNReal w)
      atTop (𝓝 (Q w))) :
    (∫ w, Q w ∂P) = ∫ w, M 0 w ∂P := by sorry
