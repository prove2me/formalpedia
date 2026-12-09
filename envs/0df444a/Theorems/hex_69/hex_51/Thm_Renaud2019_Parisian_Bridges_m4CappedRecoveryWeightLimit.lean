-- Prove2me | Theorems.hex_69.hex_51.Thm_Renaud2019_Parisian_Bridges_m4CappedRecoveryWeightLimit
-- name    : Renaud2019.Parisian.Bridges.m4CappedRecoveryWeightLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:48:46.761468+00:00
-- url     : https://prove2.me/theorems/6951893d-b643-5067-9112-86a7a0f75ec0
-- title:
--   Capped recovery weight limit
-- statement:
--   Finite recovery horizons exhaust the exact weighted recovery mass including the possibility of never recovering.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic

open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Finite recovery horizons exhaust the exact weighted recovery mass
including the possibility of never recovering. -/

theorem Renaud2019.Parisian.Bridges.m4CappedRecoveryWeightLimit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : Ω → ℝ≥0∞) (hT : Measurable T) (w : Ω → ℝ≥0∞) (hw : Measurable w) :
    (⨆ n : ℕ, ∫⁻ ω, if T ω ≤ (n:ℝ≥0∞) then w ω else 0 ∂P) =
      ∫⁻ ω, if T ω < ⊤ then w ω else 0 ∂P := by sorry
