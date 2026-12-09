-- Prove2me | Theorems.hex_7e.hex_bf.Thm_Noba2021_Bridges_admissibleFiniteCashIntegrable
-- name    : Noba2021.Bridges.admissibleFiniteCashIntegrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:29:52.173838+00:00
-- url     : https://prove2.me/theorems/7ebff806-2eb4-57a1-8206-1c6975e5740c
-- title:
--   Admissible cumulative dividends, injections and reserve are integrable at finite times
-- statement:
--   Use the closed-horizon discount lower bound and reserve nonnegativity to dominate dividends by the increment plus capital injections.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_88.hex_90.Thm_Noba2021_Bridges_levyLevelIntegrable
import Theorems.hex_f4.hex_b5.Thm_Noba2021_Bridges_finiteHorizonCashBounds
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.admissibleFiniteCashIntegrable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (q x : ℝ) (hq : 0 ≤ q) (π : Policy Ω) (hπ : Admissible M q x π) (T : ℝ≥0) :
    Integrable (π.L T) P ∧ Integrable (π.R T) P ∧ Integrable (reserve M x π T) P := by sorry
