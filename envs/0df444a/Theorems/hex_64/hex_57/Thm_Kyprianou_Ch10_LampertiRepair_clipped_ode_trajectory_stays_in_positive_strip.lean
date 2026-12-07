-- Prove2me | Theorems.hex_64.hex_57.Thm_Kyprianou_Ch10_LampertiRepair_clipped_ode_trajectory_stays_in_positive_strip
-- name    : Kyprianou.Ch10.LampertiRepair.clipped_ode_trajectory_stays_in_positive_strip
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T13:58:18.857482+00:00
-- url     : https://prove2.me/theorems/6457b4dc-1b6a-51f6-9cd8-8e774d80f709
-- title:
--   First-exit and integrating-factor bounds keep a trajectory in a positive strip
-- statement:
--   The left and right exponential barriers exclude the first exit from the clipped strip.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Set
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.clipped_ode_trajectory_stays_in_positive_strip (F y : ℝ → ℝ) (x T l R A B : ℝ)
    (hT : 0 ≤ T) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hl : 0 < l) (hx : 0 < x)
    (hlx : l < x * Real.exp (-(A*T))) (hRx : (1+x) * Real.exp (B*T) - 1 < R)
    (hy0 : y 0 = x)
    (hy : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (F (y t)) (Icc 0 T) t)
    (hV : ∀ z ∈ Ioo l R, -A*z ≤ F z ∧ F z ≤ B*(1+z)) :
    ∀ t ∈ Icc 0 T, y t ∈ Ioo l R := by sorry
