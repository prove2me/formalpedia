-- Prove2me | Theorems.hex_b6.hex_e7.Thm_Mata2024_Bridges_regulatorPathDiscountClip
-- name    : Mata2024.Bridges.regulatorPathDiscountClip
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:30:38.778949+00:00
-- url     : https://prove2.me/theorems/b6e7956f-f909-55fd-96b1-b4022414a3ef
-- title:
--   Negative time is irrelevant to regulator discounting
-- statement:
--   The zero extension of a cumulative regulator has no mass at negative times, so clipping the evaluation time does not change its integral.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.regulatorPathDiscountClip (A : ℝ≥0 → ℝ) (hAm : Monotone A) (hA0 : 0 ≤ A 0)
    (hAr : ∀ t, ContinuousWithinAt A (Ici t) t) (f : ℝ → ℝ≥0∞) :
    (∫⁻ t, f (t.toNNReal : ℝ) ∂pathMeasure A) = ∫⁻ t, f t ∂pathMeasure A := by sorry
