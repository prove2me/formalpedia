-- Prove2me | Theorems.hex_8e.hex_36.Thm_Mata2024_Bridges_discountStieltjes
-- name    : Mata2024.Bridges.discountStieltjes
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:32:41.147996+00:00
-- url     : https://prove2.me/theorems/8e36a58f-f4f7-5610-b285-e503fdf11dd1
-- title:
--   Variable-discount Stieltjes Tonelli formula
-- statement:
--   Integrate the discount tail density against the Stieltjes measure and swap integrals; the inner mass is the cumulative regulator including its time-zero atom.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.discountStieltjes (k : ℝ → ℝ) (hk : Measurable k) (hloc : LocallyIntegrable k volume)
    (a b : ℝ) (ha : 0 < a) (hkB : ∀ t, a ≤ k t ∧ k t ≤ b)
    (A : ℝ≥0 → ℝ) (hAm : Monotone A) (hA0 : 0 ≤ A 0)
    (hAr : ∀ t, ContinuousWithinAt A (Ici t) t) :
    let D (t : ℝ) := Real.exp (-(∫ u in (0:ℝ)..t,k u))
    (∫⁻ t, ENNReal.ofReal (D t) ∂pathMeasure A) =
      ∫⁻ t in Ici (0:ℝ), ENNReal.ofReal (k t*D t)*ENNReal.ofReal (A t.toNNReal) := by sorry
