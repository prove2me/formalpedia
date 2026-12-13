-- Prove2me | Theorems.hex_b0.hex_59.Thm_RefractedLevy2010_Bridges_orderedInitialComparison
-- name    : RefractedLevy2010.Bridges.orderedInitialComparison
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:31:49.098693+00:00
-- url     : https://prove2.me/theorems/b059cd70-bfc8-569d-9fe1-c6caac181d77
-- title:
--   Order and unit Lipschitz comparison in starting reserve
-- statement:
--   A continuous integral correction cannot leave the interval between zero and the starting reserve difference. Monotonicity of the feedback gives the sign on each boundary.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set

theorem RefractedLevy2010.Bridges.orderedInitialComparison
    (F u v r : ℝ → ℝ) (hr : Monotone r) (x y δ T : ℝ) (hδ : 0 ≤ δ) (hT : 0 ≤ T) (hxy : x ≤ y)
    (huI : ∀ a b, IntervalIntegrable (fun t => r (u t)) volume a b)
    (hvI : ∀ a b, IntervalIntegrable (fun t => r (v t)) volume a b)
    (hu : ∀ t ∈ Icc (0 : ℝ) T, u t = x+F t - δ * ∫ s in (0 : ℝ)..t, r (u s))
    (hv : ∀ t ∈ Icc (0 : ℝ) T, v t = y+F t - δ * ∫ s in (0 : ℝ)..t, r (v s)) :
    ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ v t-u t ∧ v t-u t ≤ y-x  := by sorry
