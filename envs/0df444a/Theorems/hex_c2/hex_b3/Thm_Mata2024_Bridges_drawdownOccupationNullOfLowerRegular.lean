-- Prove2me | Theorems.hex_c2.hex_b3.Thm_Mata2024_Bridges_drawdownOccupationNullOfLowerRegular
-- name    : Mata2024.Bridges.drawdownOccupationNullOfLowerRegular
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:33:57.002375+00:00
-- url     : https://prove2.me/theorems/c2b3b47b-8b70-5f42-8789-a1a40d72138d
-- title:
--   Drawdown Occupation Null Of Lower Regular
-- statement:
--   Drawdown Occupation Null Of Lower Regular. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.drawdownOccupationNullOfLowerRegular {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Noba2021.Model P F)
    (hReg : ∀ᵐ ω ∂P, Noba2021.firstBelow M.X 0 ω = 0)
    (D : ℝ≥0→Ω→ℝ) (haD : Adapted F D)
    (hmD : Measurable (fun z : Ω×ℝ => D z.2.toNNReal z.1))
    (hD : ∀ᵐ ω ∂P, ∀ t,D t ω = LevyExtrema.SBA.runSup (fun u => M.X u ω) t-M.X t ω)
    (a : ℝ) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), D t.toNNReal ω ≠ a := by sorry
