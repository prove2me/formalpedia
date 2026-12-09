-- Prove2me | Theorems.hex_92.hex_e3.Thm_Noba2021_Bridges_extendVerificationToNegativeReserve
-- name    : Noba2021.Bridges.extendVerificationToNegativeReserve
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:55:09.129964+00:00
-- url     : https://prove2.me/theorems/92e3a34d-b36e-590c-9fee-013d1451545e
-- title:
--   Extend verification to negative initial reserves
-- statement:
--   Shift the initial injection and use the exact affine formula.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_7d.hex_30.Thm_Noba2021_Bridges_negativeReservePolicyShift
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.extendVerificationToNegativeReserve {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q β : ℝ) (w : ℝ → ℝ)
    (hpos : ∀ x ≥ 0, optimalValue M q β x ≤ (w x : EReal))
    (hneg : ∀ x ≤ 0, w x = w 0 + β*x) :
    ∀ x : ℝ, optimalValue M q β x ≤ (w x : EReal) := by sorry
