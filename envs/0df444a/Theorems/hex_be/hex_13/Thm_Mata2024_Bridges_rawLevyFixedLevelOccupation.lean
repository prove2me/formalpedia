-- Prove2me | Theorems.hex_be.hex_13.Thm_Mata2024_Bridges_rawLevyFixedLevelOccupation
-- name    : Mata2024.Bridges.rawLevyFixedLevelOccupation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:21:16.141965+00:00
-- url     : https://prove2.me/theorems/be130094-2fae-5988-a91f-04e60fde6d37
-- title:
--   Raw Levy Fixed Level Occupation
-- statement:
--   Raw Levy Fixed Level Occupation. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.rawLevyFixedLevelOccupation {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (μ : Measure ℝ) [SFinite μ]
    (hLevel : ∀ a : ℝ, ∀ᵐ t ∂μ, P {ω | M.X t.toNNReal ω = a} = 0) :
    let D := P.map (fun ω u => M.X u ω)
    ∃ G : ℝ≥0×(ℝ≥0→ℝ)→ℝ, Measurable G ∧
      (∀ X : ℝ≥0→ℝ,(∀ t, ContinuousWithinAt X (Ici t) t) → ∀ t,G (t,X) = X t) ∧
      ∀ a : ℝ, (D.prod μ) {z | G (z.2.toNNReal,z.1) = a} = 0 := by sorry
