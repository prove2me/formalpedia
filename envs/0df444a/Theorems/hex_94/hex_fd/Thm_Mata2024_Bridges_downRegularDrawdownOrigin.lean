-- Prove2me | Theorems.hex_94.hex_fd.Thm_Mata2024_Bridges_downRegularDrawdownOrigin
-- name    : Mata2024.Bridges.downRegularDrawdownOrigin
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T15:16:00.514774+00:00
-- url     : https://prove2.me/theorems/94fd6541-e857-5f70-83d1-8cc6f5dddeb8
-- title:
--   Lower regularity implies immediate drawdown
-- statement:
--   An upper-reflected path started from zero is at most the original path, so immediate strictly negative passage of the latter implies immediate drawdown.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.downRegularDrawdownOrigin {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (h : downRegular M) :
    ∀ᵐ ω ∂P, strictBelow (upper M 0 0) 0 ω = 0 := by sorry
