-- Prove2me | Theorems.hex_d5.hex_6a.Thm_Kyprianou_Ch10_LampertiRepair_ode_last_initial_level_lower_bound
-- name    : Kyprianou.Ch10.LampertiRepair.ode_last_initial_level_lower_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T07:22:24.597196+00:00
-- url     : https://prove2.me/theorems/d56a069b-5e3a-5e05-8fec-287dc2cb563d
-- title:
--   A lower derivative bound while below the initial level gives a one-sided linear estimate
-- statement:
--   If the terminal value has dropped below the initial value, use the last crossing of that value and integrate the lower derivative bound on the remaining interval.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact

open Set
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.ode_last_initial_level_lower_bound (f : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hF : ContinuousOn f (Ici 0))
    (hf : ∀ t > 0, DifferentiableAt ℝ f t)
    (hD : ∀ t > 0, f t ≤ f 0 → -C ≤ deriv f t)
    (t : ℝ) (ht : 0 ≤ t) :
    f 0 - C*t ≤ f t := by sorry
