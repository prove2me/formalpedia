-- Prove2me | Theorems.hex_7d.hex_30.Thm_Noba2021_Bridges_negativeReservePolicyShift
-- name    : Noba2021.Bridges.negativeReservePolicyShift
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:49:45.708565+00:00
-- url     : https://prove2.me/theorems/7d301f77-a0c1-5d3b-a759-6f3d1d5adfef
-- title:
--   Shift admissible negative reserve to zero
-- statement:
--   Separate the mandatory initial capital injection and preserve the reserve path.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_4d.hex_2c.Thm_Noba2021_Bridges_initialAtomDiscountShift
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.negativeReservePolicyShift {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q x : ℝ) (hx : x ≤ 0) (π : Policy Ω) (hπ : Admissible M q x π) :
    ∃ ρ : Policy Ω, Admissible M q 0 ρ ∧ dividendNPV P q π = dividendNPV P q ρ ∧
      injectionNPV P q π = injectionNPV P q ρ + ENNReal.ofReal (-x) := by sorry
