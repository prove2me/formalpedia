-- Prove2me | Theorems.hex_a9.hex_6d.Thm_Noba2021_Bridges_measurableReflectedExitFunctional
-- name    : Noba2021.Bridges.measurableReflectedExitFunctional
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:34:41.152322+00:00
-- url     : https://prove2.me/theorems/a96dae5a-9a2d-5dcc-8eda-ffb05aaba504
-- title:
--   Measurable future reflected exit functional
-- statement:
--   Use rational path coordinates for the running maximum and the strict exit, with exact agreement on càdlàg paths.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_63.hex_92.Thm_Noba2021_Bridges_rationalPathRunningSup
import Theorems.hex_59.hex_7e.Thm_Noba2021_Bridges_rationalStrictCrossing
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Theorems.hex_6f.hex_a7.Thm_Noba2021_Bridges_cadlagCompactBound
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.measurableReflectedExitFunctional (c a : ℝ) (hc : 0 ≤ c) :
    ∃ G : (ℝ≥0 → ℝ) → ℝ≥0∞, Measurable G ∧
      ∀ p : ℝ≥0 → ℝ, IsCadlag p → p 0 = 0 →
        G p = firstAbove (fun t (_ : Unit) =>
          max c (LevyExtrema.SBA.runSup p t)-p t) a () := by sorry
