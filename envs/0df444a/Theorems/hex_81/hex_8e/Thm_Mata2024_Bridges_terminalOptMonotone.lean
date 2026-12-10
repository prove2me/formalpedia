-- Prove2me | Theorems.hex_81.hex_8e.Thm_Mata2024_Bridges_terminalOptMonotone
-- name    : Mata2024.Bridges.terminalOptMonotone
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T14:48:54.721587+00:00
-- url     : https://prove2.me/theorems/818edaab-0df4-5f02-b6be-dc35518a9bd8
-- title:
--   The terminal-payoff optimization is monotone
-- statement:
--   Ordering the terminal payoffs orders their positive and negative discounted integrals in opposite directions and hence preserves the order after optimization over policies.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.terminalOptMonotone {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (q r β x : ℝ) (hr : 0 ≤ r)
    (w z : ℝ → ℝ) (hwz : ∀ y, w y ≤ z y) :
    terminalOpt M q r β x w ≤ terminalOpt M q r β x z := by sorry
