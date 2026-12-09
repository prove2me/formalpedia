-- Prove2me | Theorems.hex_85.hex_02.Thm_Noba2021_Bridges_discountedCumulativeCountSandwich
-- name    : Noba2021.Bridges.discountedCumulativeCountSandwich
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:52:52.374322+00:00
-- url     : https://prove2.me/theorems/850220e7-0564-52ac-a9a8-6a75e2e43f52
-- title:
--   Laplace transform of a cumulative regulator count sandwich
-- statement:
--   Cumulative comparisons with narrow and wide counts give the discounted inequalities by the regulator Laplace formula and positive integration.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b3.hex_8b.Thm_Noba2021_Bridges_cashCumulativeLaplace
import Theorems.hex_79.hex_ee.Thm_Noba2021_Bridges_discountedCountingLaplace
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.discountedCumulativeCountSandwich (A : ℝ≥0 → ℝ) (hA : Monotone A) (hA0 : 0≤A 0)
    (hAr : ∀ t, ContinuousWithinAt A (Ici t) t)
    (U V : ℕ → WithTop ℝ≥0) (q : ℝ) (hq : 0<q)
    (h : ∀ t : ℝ≥0,
      (∑' i, if V i≤(t:WithTop ℝ≥0) then (1:ℝ≥0∞) else 0) ≤ ENNReal.ofReal (A t) ∧
        ENNReal.ofReal (A t) ≤ (∑' i, if U i≤(t:WithTop ℝ≥0) then (1:ℝ≥0∞) else 0)) :
    (∑' i, ENNReal.ofReal (disc q (V i))) ≤ discountedIntegral q A ∧
      discountedIntegral q A ≤ (∑' i, ENNReal.ofReal (disc q (U i))) := by sorry
