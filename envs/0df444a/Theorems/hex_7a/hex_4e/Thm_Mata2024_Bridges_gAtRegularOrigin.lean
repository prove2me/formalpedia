-- Prove2me | Theorems.hex_7a.hex_4e.Thm_Mata2024_Bridges_gAtRegularOrigin
-- name    : Mata2024.Bridges.gAtRegularOrigin
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T15:16:07.049951+00:00
-- url     : https://prove2.me/theorems/7a4e4ca4-a1a2-56d4-990f-3357a9e265de
-- title:
--   The candidate slope at immediate drawdown
-- statement:
--   If the drawdown kills immediately from zero, its terminal occupation vanishes and the candidate slope is beta.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.gAtRegularOrigin {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (α r β : ℝ) (w : ℝ → ℝ)
    (h : ∀ᵐ ω ∂P, strictBelow (upper M 0 0) 0 ω = 0) : g M α r β w 0 = β := by sorry
