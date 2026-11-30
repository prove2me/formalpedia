-- Prove2me | Theorems.hex_57.hex_7b.Thm_Kyprianou_Ch05_bivariateProjectionLaplaceAnchorV1
-- name    : Kyprianou.Ch05.bivariateProjectionLaplaceAnchorV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:36:58.498852+00:00
-- url     : https://prove2.me/theorems/577b0a6e-bb55-514f-b793-d2e4a8cc9c40
-- title:
--   Bivariate projection real-axis Laplace anchor
-- statement:
--   The nonnegative linear projection of the bivariate subordinator has its complex Laplace transform on the positive real axis given by the projected drift and Lévy measure exponent.
-- source:
--   Kyprianou (2006), Chapter 5, bivariate marginal law.

import Definitions.hex_de.hex_e2.Def_Kyprianou_Ch05_BivariateKilledSubordinator
import Theorems.hex_b6.hex_12.Thm_Kyprianou_Ch02_levyCoordinateAEMeasurableV1
import Theorems.hex_8e.hex_cf.Thm_Kyprianou_Ch05_weightedPositivePushforwardIntegralV1
open MeasureTheory ProbabilityTheory Filter Set Complex Topology
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.bivariateProjectionLaplaceAnchorV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : NNReal → Ω → ℝ) (death : Ω → WithTop NNReal)
    (η dX dY : ℝ) (Pi : Measure (ℝ × ℝ))
    (h : Kyprianou.Ch05.IsKilledBivariateSubordinator P X Y death η dX dY Pi)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (t : NNReal) (r : ℝ) (hr : 0 < r) :
    let q := fun z : ℝ × ℝ => a*z.1+b*z.2
    (∫ y, Complex.exp (-(r : ℂ) * (y : ℂ)) ∂(P.map (fun w => q (X t w,Y t w)))) =
      Complex.exp (-((t : ℝ) : ℂ) * (((dX*a+dY*b : ℝ) : ℂ) * (r : ℂ) +
        ∫ z, (1 - Complex.exp (-(r : ℂ) * (q z : ℂ))) ∂Pi)) := by sorry
