-- Prove2me | Theorems.hex_4d.hex_38.Thm_Mata2024_Bridges_admissibleFiniteCashFromUnitMoment
-- name    : Mata2024.Bridges.admissibleFiniteCashFromUnitMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:37:32.70165+00:00
-- url     : https://prove2.me/theorems/4d38bd4d-6e61-52b2-a32f-511c21766521
-- title:
--   admissibleFiniteCashFromUnitMoment
-- statement:
--   Finite-horizon cash and reserve integrability follows from the unit increment moment and admissibility.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.admissibleFiniteCashFromUnitMoment {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Integrable (M.X 1) P)
    (q x : ℝ) (hq : 0 ≤ q) (π : Policy Ω) (hπ : Admissible M q x π) (T : ℝ≥0) :
    Integrable (π.L T) P ∧ Integrable (π.R T) P ∧ Integrable (reserve M x π T) P := by sorry
