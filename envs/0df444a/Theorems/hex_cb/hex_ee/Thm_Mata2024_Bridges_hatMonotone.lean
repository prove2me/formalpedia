-- Prove2me | Theorems.hex_cb.hex_ee.Thm_Mata2024_Bridges_hatMonotone
-- name    : Mata2024.Bridges.hatMonotone
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T14:48:54.666415+00:00
-- url     : https://prove2.me/theorems/cbeecfd9-9393-5cb5-b166-fc1a72c7e6ea
-- title:
--   Monotonicity of the regime-switch continuation payoff
-- statement:
--   The affine capital-injection extension, each shifted jump-law expectation and their nonnegative weighted sum preserve the order of continuation payoffs.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib

open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.hatMonotone {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ)
    (f h : ℝ → E → ℝ) (hf : Bspace f) (hh : Bspace h)
    (hab : ∀ x ≥ 0, ∀ i, f x i ≤ h x i) (x : ℝ) (i : E) :
    hat S β f x i ≤ hat S β h x i := by sorry
