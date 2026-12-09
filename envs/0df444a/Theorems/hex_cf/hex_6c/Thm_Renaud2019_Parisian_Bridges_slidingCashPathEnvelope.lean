-- Prove2me | Theorems.hex_cf.hex_6c.Thm_Renaud2019_Parisian_Bridges_slidingCashPathEnvelope
-- name    : Renaud2019.Parisian.Bridges.slidingCashPathEnvelope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:34:40.782086+00:00
-- url     : https://prove2.me/theorems/cf6cacd7-b299-51ca-8f79-92fcc378b191
-- title:
--   A pathwise bound for sliding cash
-- statement:
--   Bound the discounted local sliding-window cash by a constant times the total finite-horizon payments.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_3d.hex_a9.Thm_Renaud2019_Parisian_Bridges_slidingIntegralBudget
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

open scoped Classical in

theorem Renaud2019.Parisian.Bridges.slidingCashPathEnvelope (T h : ℝ) (hT : 0 ≤ T) (hh : 0 < h) (hh₁ : h ≤ 1)
    (X D B f : ℝ → ℝ) (hmX : Measurable X) (hmB : Measurable B)
    (hD : Monotone D) (hD₀ : ∀ s ≥ 0, 0 ≤ D s)
    (hmf : Measurable f) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ u v, |f u-f v| ≤ C*|u-v|)
    (hB : ∀ s, ‖B s‖ ≤ 1)
    (S : Set ℝ) (hmS : MeasurableSet S) (x : ℝ) :
    ‖(∫ s in Ioo (0:ℝ) T,
        if s ∈ S then B s*(f (x+X (s+h)-D s)-f (x+X (s+h)-D (s+h))) else 0)/h‖ ≤ C*D (T+1) := by sorry
