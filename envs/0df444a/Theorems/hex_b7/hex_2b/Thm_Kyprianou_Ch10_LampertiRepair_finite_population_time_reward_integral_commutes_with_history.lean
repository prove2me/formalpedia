-- Prove2me | Theorems.hex_b7.hex_2b.Thm_Kyprianou_Ch10_LampertiRepair_finite_population_time_reward_integral_commutes_with_history
-- name    : Kyprianou.Ch10.LampertiRepair.finite_population_time_reward_integral_commutes_with_history
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T06:50:43.81896+00:00
-- url     : https://prove2.me/theorems/b72b06cc-a8bb-536f-ba02-6ef844ee0c65
-- title:
--   A bounded population reward commutes with the history integral
-- statement:
--   Use a jointly measurable version and Fubini on the finite restricted time and path measures.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.finite_population_time_reward_integral_commutes_with_history
    {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (x : Time) (A : Set Ω)
    (H : ℝ × Ω → Mass) (hH : Measurable H)
    (hVersion : ∀ᵐ w ∂Y.law x, ∀ s : ℝ, H (s,w) = Y.process s.toNNReal w)
    (G : Mass → ℝ) (hG : Measurable G) (C : ℝ) (hC : ∀ z, ‖G z‖ ≤ C)
    (a b : ℝ) (hab : a ≤ b) :
    (∫ t in a..b, ∫ w in A, G (Y.process t.toNNReal w) ∂Y.law x) =
    ∫ w in A, (∫ t in a..b, G (H (t,w))) ∂Y.law x := by sorry
