-- Prove2me | Theorems.hex_b1.hex_3d.Thm_Renaud2019_Parisian_Bridges_m4FiniteBellmanEpsilonTelescope
-- name    : Renaud2019.Parisian.Bridges.m4FiniteBellmanEpsilonTelescope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:02:14.332274+00:00
-- url     : https://prove2.me/theorems/b13da9f9-7703-54c8-bef9-f7bc2ad2e1ba
-- title:
--   Finite Bellman lower bounds telescope with a controlled error
-- statement:
--   Add each one-step epsilon error to obtain a total at most the grid length times epsilon.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open MeasureTheory
open scoped ENNReal BigOperators
set_option autoImplicit false

/-- Finite-horizon ε-maximisation loses at most one ε at each date.
This avoids subtracting extended nonnegative integrals. -/

theorem Renaud2019.Parisian.Bridges.m4FiniteBellmanEpsilonTelescope {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (n : ℕ) (cash future : ℕ → Ω → ℝ≥0∞) (ε : ℝ≥0∞)
    (hc : ∀ i, Measurable (cash i))
    (hstep : ∀ i < n,
      (∫⁻ ω, future i ω ∂P) ≤ (∫⁻ ω, cash i ω+future (i+1) ω ∂P)+ε) :
    (∫⁻ ω, future 0 ω ∂P) ≤
      (∫⁻ ω, ∑ i ∈ Finset.range n, cash i ω ∂P)+(∫⁻ ω, future n ω ∂P)+(n:ℝ≥0∞)*ε := by sorry
