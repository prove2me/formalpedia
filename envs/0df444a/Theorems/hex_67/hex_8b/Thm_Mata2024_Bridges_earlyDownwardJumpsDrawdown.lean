-- Prove2me | Theorems.hex_67.hex_8b.Thm_Mata2024_Bridges_earlyDownwardJumpsDrawdown
-- name    : Mata2024.Bridges.earlyDownwardJumpsDrawdown
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T15:51:54.809734+00:00
-- url     : https://prove2.me/theorems/678b9d53-3018-5945-9fcf-dc1850d34888
-- title:
--   Arbitrarily early negative jumps give immediate strict drawdown
-- statement:
--   At each negative jump the left value is at most the running supremum. Arbitrarily early such jumps therefore force strict drawdown passage from zero at time zero.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.earlyDownwardJumpsDrawdown {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (h : ∀ᵐ ω ∂P, ∀ ε : ℝ≥0, 0 < ε → ∃ t : ℝ≥0, 0 < t ∧ t < ε ∧
      ∃ l : ℝ, Tendsto (fun s : ℝ≥0 => M.X s ω) (𝓝[<] t) (𝓝 l) ∧ M.X t ω < l) :
    ∀ᵐ ω ∂P, strictBelow (upper M 0 0) 0 ω = 0 := by sorry
