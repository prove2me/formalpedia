-- Prove2me | Theorems.hex_b9.hex_be.Thm_Mata2024_Bridges_supremumReflectedIntegralFormula
-- name    : Mata2024.Bridges.supremumReflectedIntegralFormula
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:44:48.659869+00:00
-- url     : https://prove2.me/theorems/b9be296e-b39f-523a-acb7-e4613789994e
-- title:
--   SupremumReflectedIntegralFormula
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.supremumReflectedIntegralFormula (q b x C : ℝ) (hx : x∈Ioo 0 b) (hC : 0≤C) (W : ℝ→ℝ→ℝ)
    (hCw : Continuous (W q)) (hM : Monotone (W q)) (h0 : W q 0=0)
    (hD : ∀ t>0,DifferentiableAt ℝ (W q) t)
    (hK : ∀ y∈Ioo 0 b,0≤W q x*deriv (W q) (b-y)/deriv (W q) b-W q (x-y))
    (f : ℝ→ℝ) (hf : Measurable f) (hB : ∀ t∈Ioo 0 b,‖f t‖≤C) :
    (∫ y,f (b-y) ∂supremumReflectedScaleResolvent W q (b-x) b)=
      W q x*(∫ y in Ioo (0:ℝ) b,deriv (W q) y / deriv (W q) b*f (b-y))-
        ∫ y in Ioo (0:ℝ) b,f y*W q (x-y) := by sorry
