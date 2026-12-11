-- Prove2me | Theorems.hex_57.hex_2c.Thm_Mata2024_Bridges_discountedRegulatorsFromSegmentBounds
-- name    : Mata2024.Bridges.discountedRegulatorsFromSegmentBounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:45:57.966835+00:00
-- url     : https://prove2.me/theorems/572c6af2-7ae1-5656-a024-15ef0cebfb8e
-- title:
--   Stieltjes cash bound from a discounted segment envelope
-- statement:
--   A cumulative pathwise bound by a nonnegative sum of segment costs yields its discounted cash analogue by the hazard tail identity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.discountedRegulatorsFromSegmentBounds (k : ℝ → ℝ) (hk : Measurable k) (hloc : LocallyIntegrable k volume)
    (a c x : ℝ) (ha : 0 < a) (hkB : ∀ t, a ≤ k t ∧ k t ≤ c)
    (L R : ℝ≥0 → ℝ)
    (hLm : Monotone L) (hL0 : 0 ≤ L 0) (hLr : ∀ t, ContinuousWithinAt L (Ici t) t)
    (hRm : Monotone R) (hR0 : 0 ≤ R 0) (hRr : ∀ t, ContinuousWithinAt R (Ici t) t)
    (τ : ℕ → ℝ≥0) (b : ℕ → ℝ≥0∞)
    (hPath : ∀ t : ℝ≥0, ENNReal.ofReal (L t) ≤ ENNReal.ofReal x +
      (∑' n, if τ n ≤ t then b n else 0) + ENNReal.ofReal (R t)) :
    let D (t : ℝ) := Real.exp (-(∫ u in (0:ℝ)..t,k u))
    let cash (A : ℝ≥0 → ℝ) := ∫⁻ t, ENNReal.ofReal (D t) ∂pathMeasure A
    cash L ≤ ENNReal.ofReal x + (∑' n, ENNReal.ofReal (D (τ n : ℝ))*b n) + cash R := by sorry
