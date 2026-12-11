-- Prove2me | Theorems.hex_a6.hex_80.Thm_Mata2024_Bridges_infiniteNegativeActivityEarlyJumps
-- name    : Mata2024.Bridges.infiniteNegativeActivityEarlyJumps
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:24:09.742699+00:00
-- url     : https://prove2.me/theorems/a680e3b3-5de0-52f7-81a5-df6db038b17e
-- title:
--   Infinite Negative Activity Early Jumps
-- statement:
--   Infinite Negative Activity Early Jumps. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_d3.hex_0d.Def_Kyprianou_Ch04_PathJumpAndItoIntegral
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024 Kyprianou.Ch04
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem Mata2024.Bridges.infiniteNegativeActivityEarlyJumps {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hinf : M.ν (Iio (0:ℝ)) = ⊤) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, 0<T → ∃ t : ℝ≥0, 0<t ∧ t<T ∧ ∃ l : ℝ,
      Tendsto (fun s => M.X s ω) (𝓝[<] t) (𝓝 l) ∧ M.X t ω < l := by sorry
