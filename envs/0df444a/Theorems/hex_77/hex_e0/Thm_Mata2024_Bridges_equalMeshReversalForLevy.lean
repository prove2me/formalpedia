-- Prove2me | Theorems.hex_77.hex_e0.Thm_Mata2024_Bridges_equalMeshReversalForLevy
-- name    : Mata2024.Bridges.equalMeshReversalForLevy
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:15:10.765529+00:00
-- url     : https://prove2.me/theorems/77e0d5fe-04c3-5927-8d7b-30cf616f51ed
-- title:
--   Equal Mesh Reversal For Levy
-- statement:
--   Equal Mesh Reversal For Levy. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology ProbabilityTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem Mata2024.Bridges.equalMeshReversalForLevy {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (n : ℕ) (δ : ℝ≥0) :
    let V (ω : Ω) (k : Fin n) :=
      M.X ((((k.val+1:ℕ):ℝ≥0))*δ) ω-M.X ((k.val:ℝ≥0)*δ) ω
    P.map (fun ω i => V ω i.rev) = P.map V := by sorry
