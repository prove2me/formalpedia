-- Prove2me | Theorems.hex_91.hex_c6.Thm_Renaud2019_Parisian_Bridges_m4FiniteGridClockTruncationLimit
-- name    : Renaud2019.Parisian.Bridges.m4FiniteGridClockTruncationLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:05:55.78359+00:00
-- url     : https://prove2.me/theorems/91c6c568-d4f8-54bb-8688-f4091b703063
-- title:
--   Finite grid clock truncation limit
-- statement:
--   If every bounded physical interval is eventually covered by the finite grid horizons, passing-level clock convergence persists after truncating to those horizons.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Order.Filter.AtTopBot.Basic

open Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- If every bounded physical interval is eventually covered by the
finite grid horizons, passing-level clock convergence persists after
truncating to those horizons. -/

theorem Renaud2019.Parisian.Bridges.m4FiniteGridClockTruncationLimit (g : ℕ → ℕ → ℝ≥0∞) (r : ℕ → ℕ → Prop) (N : ℕ → ℕ)
    (T : ℝ≥0∞)
    (hT : Tendsto (fun n => ⨅ (k : ℕ) (_ : r n k), g n k) atTop (𝓝 T))
    (hN : ∀ b : ℝ≥0∞, b < ⊤ → ∀ᶠ n in atTop, ∀ k, g n k < b → k < N n) :
    Tendsto (fun n => ⨅ (k : ℕ) (_ : k < N n ∧ r n k), g n k) atTop (𝓝 T) := by sorry
