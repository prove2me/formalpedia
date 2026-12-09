-- Prove2me | Theorems.hex_8f.hex_b5.Thm_Renaud2019_Parisian_Bridges_m4FiniteBellmanTelescope
-- name    : Renaud2019.Parisian.Bridges.m4FiniteBellmanTelescope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:02:06.877738+00:00
-- url     : https://prove2.me/theorems/8fb586b3-9b83-576c-ac03-86d383840e47
-- title:
--   Finite Bellman upper bounds telescope
-- statement:
--   Add successive expected inequalities for nonnegative extended cash; no subtraction of infinite values is used.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open MeasureTheory
open scoped ENNReal BigOperators
set_option autoImplicit false

/-- Finite-horizon Bellman upper bounds add without subtraction, so they
remain valid for all nonnegative extended integrals. No Markov property
of the chosen actions is assumed. -/

theorem Renaud2019.Parisian.Bridges.m4FiniteBellmanTelescope {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (n : ℕ) (cash future : ℕ → Ω → ℝ≥0∞)
    (hc : ∀ i, Measurable (cash i))
    (hstep : ∀ i < n,
      (∫⁻ ω, (cash i ω + future (i+1) ω) ∂P) ≤ (∫⁻ ω, future i ω ∂P)) :
    (∫⁻ ω, (∑ i ∈ Finset.range n, cash i ω) ∂P) + (∫⁻ ω, future n ω ∂P) ≤
      ∫⁻ ω, future 0 ω ∂P := by sorry
