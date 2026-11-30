-- Prove2me | Theorems.hex_ab.hex_0c.Thm_Kyprianou_Ch05_bivariateProjectionCharacteristicV1
-- name    : Kyprianou.Ch05.bivariateProjectionCharacteristicV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T09:25:11.080154+00:00
-- url     : https://prove2.me/theorems/ab0c076d-6359-5f40-b80e-5db420cce98f
-- title:
--   Bivariate projection characteristic function
-- statement:
--   Each nonnegative linear projection of the bivariate subordinator has the characteristic function associated with its projected drift and positive weighted Lévy measure.
-- source:
--   Kyprianou (2006), Chapter 5, bivariate marginal law.

import Definitions.hex_de.hex_e2.Def_Kyprianou_Ch05_BivariateKilledSubordinator
open MeasureTheory ProbabilityTheory Filter Set Complex Topology Kyprianou.Ch05
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.bivariateProjectionCharacteristicV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : NNReal → Ω → ℝ) (death : Ω → WithTop NNReal)
    (η dX dY : ℝ) (Pi : Measure (ℝ × ℝ))
    (h : IsKilledBivariateSubordinator P X Y death η dX dY Pi)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (t : NNReal) (u : ℝ) :
    let q := fun z : ℝ × ℝ => a*z.1+b*z.2
    charFun (P.map (fun w => q (X t w,Y t w))) u =
      Complex.exp (((t : ℝ) : ℂ) *
        (∫ z in {z | 0 < q z}, (Complex.exp (Complex.I * ((u*q z : ℝ) : ℂ)) - 1) ∂Pi)
        + (((dX*a+dY*b)*(t : ℝ)*u : ℝ) : ℂ)*Complex.I) := by sorry
