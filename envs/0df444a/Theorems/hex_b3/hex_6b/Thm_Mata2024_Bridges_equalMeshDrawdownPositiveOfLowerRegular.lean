-- Prove2me | Theorems.hex_b3.hex_6b.Thm_Mata2024_Bridges_equalMeshDrawdownPositiveOfLowerRegular
-- name    : Mata2024.Bridges.equalMeshDrawdownPositiveOfLowerRegular
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:23:20.162773+00:00
-- url     : https://prove2.me/theorems/b36b01d6-d679-5ea3-a919-c385565a1b46
-- title:
--   Equal Mesh Drawdown Positive Of Lower Regular
-- statement:
--   Equal Mesh Drawdown Positive Of Lower Regular. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.equalMeshDrawdownPositiveOfLowerRegular {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hReg : ∀ᵐ ω ∂P, firstBelow M.X 0 ω = 0)
    (D : ℝ≥0→Ω→ℝ) (hmD : ∀ t, Measurable (D t))
    (hD : ∀ᵐ ω ∂P, ∀ t,D t ω = LevyExtrema.SBA.runSup (fun u => M.X u ω) t-M.X t ω)
    (T : ℝ≥0) (hT : 0 < T) :
    ∀ᵐ ω ∂P, 0 < D T ω := by sorry
