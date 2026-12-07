-- Prove2me | Theorems.hex_4d.hex_79.Thm_Kyprianou_Ch10_LampertiRepair_actual_stopped_reverse_clock_martingale_integral_history
-- name    : Kyprianou.Ch10.LampertiRepair.actual_stopped_reverse_clock_martingale_integral_history
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T07:21:45.880505+00:00
-- url     : https://prove2.me/theorems/4d7972c2-8f13-5aa9-9897-4e055f071876
-- title:
--   The true reverse clock transports the signed martingale identity on actual earlier stopped histories
-- statement:
--   Clamp both genuine occupation inverses to the same bounded stopping time. Bounded optional sampling applies inside each earlier stopped event, and exact signed change of variables replaces each compensator by the operational integral up to the requested level capped at the exit.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_stopped_reverse_clock_martingale_integral_history
    {Ω : Type*} [m : MeasurableSpace Ω] (Y : CSBPRaw Ω) (x : Time)
    (F : Filtration Time m) (M E : Time → Ω → ℝ)
    (hM : Martingale M F (Y.law x))
    (hr : ∀ᵐ w ∂Y.law x, ∀ t, ContinuousWithinAt (fun s => M s w) (Ici t) t)
    (f : Ω → ℝ → ℝ) (hf : ∀ w, Measurable (f w))
    (hRep : ∀ᵐ w ∂Y.law x, ∀ t,
      M t w = E t w - ∫ r in Ioc (0 : ℝ) (t : ℝ), (Y.process r.toNNReal w).toReal * f w r)
    (b : Ω → Mass) (hb : IsStoppingTime F b) (T : Time) (hT : ∀ w, b w ≤ (T : Mass))
    (B : Ω → ℝ) (hB : Integrable B (Y.law x))
    (hDom : ∀ᵐ w ∂Y.law x, ∀ t ≤ T+1, ‖M t w‖ ≤ B w)
    (θ : Mass → Ω → Mass) (hθ : ∀ u, IsStoppingTime F (θ u))
    (hθm : ∀ w, Monotone (fun u => θ u w))
    (hθEq : ∀ᵐ w ∂Y.law x, ∀ u, θ u w = Clock.inverse (Clock.occupation Y.process w) u)
    (c : Ω → ℝ → ℝ≥0) (hc : ∀ w, Measurable (c w))
    (hi : ∀ w a z, IntervalIntegrable (fun r => (c w r : ℝ)) volume a z)
    (δ : ℝ) (hδ : 0 < δ) (hpos : ∀ w r, δ ≤ (c w r : ℝ))
    (hAgree : ∀ᵐ w ∂Y.law x, ∀ r ∈ Ioo (0 : ℝ) (b w).toReal, Y.process r.toNNReal w = c w r)
    (u v : Time) (huv : u ≤ v) :
    ∃ (ρ : Time → Ω → Time)
      (hρ : ∀ q, IsStoppingTime F (fun w => (ρ q w : WithTop Time))),
      (∀ w q, ρ q w = (min (θ (q : Mass) w) (b w)).toNNReal) ∧
      ∀ (A : Set Ω), MeasurableSet[(hρ u).measurableSpace] A →
      (∫ w in A,
        (E (ρ u w) w -
          ∫ s in Ioc 0 (min (u : Mass) (Clock.occupation Y.process w (b w).toNNReal)).toReal,
            f w ((min (Clock.inverse (Clock.occupation Y.process w) (ENNReal.ofReal s)) (b w)).toReal))
        ∂Y.law x) =
      ∫ w in A,
        (E (ρ v w) w -
          ∫ s in Ioc 0 (min (v : Mass) (Clock.occupation Y.process w (b w).toNNReal)).toReal,
            f w ((min (Clock.inverse (Clock.occupation Y.process w) (ENNReal.ofReal s)) (b w)).toReal))
        ∂Y.law x := by sorry
