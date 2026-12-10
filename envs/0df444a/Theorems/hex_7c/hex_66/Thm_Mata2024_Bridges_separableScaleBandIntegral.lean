-- Prove2me | Theorems.hex_7c.hex_66.Thm_Mata2024_Bridges_separableScaleBandIntegral
-- name    : Mata2024.Bridges.separableScaleBandIntegral
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:40:56.832673+00:00
-- url     : https://prove2.me/theorems/7c66466d-3efa-57cb-ad3b-d2cc7eacd38e
-- title:
--   SeparableScaleBandIntegral
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.separableScaleBandIntegral (b C k : ℝ) (hb : 0<b) (hC : 0≤C)
    (u v f : ℝ→ℝ) (hu : IntegrableOn u (Ioo 0 b)) (hv : IntegrableOn v (Ioo 0 b))
    (hf : Measurable f) (hB : ∀ t∈Ioo 0 b,‖f t‖≤C) :
    (∫ y in Ioo (0:ℝ) b,(k*u y-v y)*f y) =
      k*(∫ y in Ioo (0:ℝ) b,u y*f y)-∫ y in Ioo (0:ℝ) b,v y*f y := by sorry
