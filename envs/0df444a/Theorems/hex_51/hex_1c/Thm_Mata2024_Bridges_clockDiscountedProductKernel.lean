-- Prove2me | Theorems.hex_51.hex_1c.Thm_Mata2024_Bridges_clockDiscountedProductKernel
-- name    : Mata2024.Bridges.clockDiscountedProductKernel
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:47:52.630603+00:00
-- url     : https://prove2.me/theorems/511c3e1b-11e5-502c-933f-a1210fea8e55
-- title:
--   Independent exponential clock integration against an observed path
-- statement:
--   Independent exponential clock integration against an observed path. The statement preserves the exact path and measurability assumptions of the clock reduction.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Mata2024.Bridges.clockDiscountedProductKernel {Ω U : Type} [MeasurableSpace Ω] [MeasurableSpace U]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → U) (T : Ω → ℝ)
    (hX : Measurable X) (hT : Measurable T) (hI : IndepFun T X P)
    (q r : ℝ) (hr : 0 < r) (hLaw : P.map T = expMeasure r)
    (g : ℝ≥0×U → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (-q*T ω))*g ((T ω).toNNReal,X ω) ∂P) =
      ENNReal.ofReal r*(∫⁻ ω,(∫⁻ t in Ici (0:ℝ),
        ENNReal.ofReal (Real.exp (-(q+r)*t))*g (t.toNNReal,X ω)) ∂P) := by sorry
