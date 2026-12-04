-- Prove2me | Theorems.hex_88.hex_4c.Thm_productOfNormalisedDiscountedPotentialsV1
-- name    : productOfNormalisedDiscountedPotentialsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T13:34:20.470588+00:00
-- url     : https://prove2.me/theorems/884c2508-1d16-5320-ae55-84388e5ef3cb
-- title:
--   Joint discount for a product of normalized time-height potentials
-- statement:
--   The product of two time-height potentials tilted by the same time discount and separately scaled equals their product tilted by the discount on the sum of their time coordinates and scaled by the product of their two constants.
-- source:
--   Kyprianou (2006), Theorem 7.7

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Ring
open MeasureTheory
open scoped ENNReal
set_option autoImplicit false

theorem productOfNormalisedDiscountedPotentialsV1
    (U V : Measure (ℝ × ℝ)) [SFinite V] (p : ℝ) (a b : ENNReal) :
    (a • U.withDensity (fun z => ENNReal.ofReal (Real.exp (-p*z.1)))).prod
      (b • V.withDensity (fun z => ENNReal.ofReal (Real.exp (-p*z.1)))) =
    (a*b) • (U.prod V).withDensity (fun z =>
      ENNReal.ofReal (Real.exp (-p*(z.1.1+z.2.1)))) := by sorry
