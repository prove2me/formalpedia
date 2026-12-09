-- Prove2me | Theorems.hex_b6.hex_1a.Thm_Noba2021_Bridges_drawdownRegularVersion
-- name    : Noba2021.Bridges.drawdownRegularVersion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:58:32.639072+00:00
-- url     : https://prove2.me/theorems/b61a8e2b-d0f2-57a3-88a7-544edc80c07b
-- title:
--   Everywhere càdlàg measurable drawdown version
-- statement:
--   Construct the running maximum and subtract the adapted càdlàg version.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_86.hex_87.Thm_Noba2021_Bridges_adaptedCadlagModification
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Theorems.hex_c0.hex_ba.Thm_Noba2021_Bridges_measurableEverywhereCompactPathSup
import Theorems.hex_6f.hex_a7.Thm_Noba2021_Bridges_cadlagCompactBound
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.drawdownRegularVersion {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) :
    ∃ D : ℝ≥0 → Ω → ℝ,
      (∀ t, Measurable (D t)) ∧
      (∀ ω t, ContinuousWithinAt (fun s => D s ω) (Ici t) t) ∧
      (∀ ω T, ∃ B, ∀ t ≤ T, D t ω ≤ B) ∧
      ∀ᵐ ω ∂P, ∀ t, D t ω = Kyprianou.Ch03.reflectedSup M.X 0 t ω := by sorry
