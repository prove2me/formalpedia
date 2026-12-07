-- Prove2me | Theorems.hex_62.hex_b9.Thm_Kyprianou_Ch10_LampertiRepair_actual_late_splice_compensation
-- name    : Kyprianou.Ch10.LampertiRepair.actual_late_splice_compensation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T10:03:19.453024+00:00
-- url     : https://prove2.me/theorems/62b9422c-dc73-547c-a252-e6e2483fac2f
-- title:
--   The genuine late section retains the elapsed stopped-copy compensated identity
-- statement:
--   The original part cancels when subtracting the absolute compensators, and Fubini justifies the remaining shifted interval tested on the elapsed history.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_late_splice_compensation {ξ : Type} [MeasurableSpace ξ]
    (Q : Measure ξ) [IsFiniteMeasure Q]
    (H G : ℝ × ξ → ℝ) (ψ a b l : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hl : l < a)
    (C : Set ξ)
    (hH : ∀ t : ℝ, Integrable (fun z => H (t,z)) Q)
    (hJ : ∀ s t : ℝ, Integrable H ((volume.restrict (Ioc s t)).prod Q))
    (hG : ∀ t : ℝ, Integrable (fun z => G (t,z)) Q)
    (hGJ : Integrable G ((volume.restrict (Ioc (a-l) (b-l))).prod Q))
    (hSplice : ∀ᵐ z ∂Q, ∀ t > l, H (t,z) = G (t-l,z))
    (hCopy :
      (∫ z in C, G (b-l,z) - ψ * (∫ t in a-l..b-l, G (t,z)) ∂Q) =
        ∫ z in C, G (a-l,z) ∂Q) :
    (∫ z in C, H (b,z) - ψ * (∫ t in (0:ℝ)..b,H (t,z)) ∂Q) =
      ∫ z in C, H (a,z) - ψ * (∫ t in (0:ℝ)..a,H (t,z)) ∂Q := by sorry
