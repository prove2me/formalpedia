-- Prove2me | Theorems.hex_8a.hex_ef.Thm_Mata2024_Bridges_rawMeasurableDrawdownEvaluation
-- name    : Mata2024.Bridges.rawMeasurableDrawdownEvaluation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:43:34.953765+00:00
-- url     : https://prove2.me/theorems/8aeff311-e45c-5965-9761-d59c66353474
-- title:
--   rawMeasurableDrawdownEvaluation
-- statement:
--   Construct a measurable joint raw path drawdown evaluation by a clipped countable running supremum.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_63.hex_92.Thm_Noba2021_Bridges_rationalPathRunningSup
import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Theorems.hex_6f.hex_a7.Thm_Noba2021_Bridges_cadlagCompactBound
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.rawMeasurableDrawdownEvaluation :
    ∃ G : (ℝ≥0→ℝ)×ℝ≥0 → ℝ, Measurable G ∧
      ∀ p : ℝ≥0→ℝ, IsCadlag p → p 0=0 → ∀ t,
        G (p,t)=LevyExtrema.SBA.runSup p t-p t := by sorry
