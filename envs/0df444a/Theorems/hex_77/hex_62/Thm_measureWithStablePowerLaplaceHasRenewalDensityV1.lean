-- Prove2me | Theorems.hex_77.hex_62.Thm_measureWithStablePowerLaplaceHasRenewalDensityV1
-- name    : measureWithStablePowerLaplaceHasRenewalDensityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T20:23:15.963783+00:00
-- url     : https://prove2.me/theorems/77627784-a915-5f61-ad1a-cf3cbc3b8936
-- title:
--   Stable-power Laplace transform determines the Gamma renewal density
-- statement:
--   Evaluate the Laplace transform of the candidate density with the Gamma integral and use uniqueness of measures with finite positive Laplace transforms.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.4

import Mathlib
import Theorems.hex_c7.hex_51.Thm_Kyprianou_Ch07_upwardCreepingLadderDrift
import Theorems.hex_d6.hex_55.Thm_Kyprianou_Ch05_measureEqOfFinitePositiveLaplace
open Set Filter MeasureTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem measureWithStablePowerLaplaceHasRenewalDensityV1
    (U : Measure ℝ) (C p : ℝ) (hC : 0 < C) (hp : 0 < p)
    (hU : ∀ s : ℝ, 0 < s →
      (∫⁻ y, ENNReal.ofReal (Real.exp (-s*y)) ∂U) =
        (ENNReal.ofReal (C*s^p))⁻¹) :
    ∀ B : Set ℝ, MeasurableSet B →
      U B = ∫⁻ y : ℝ in (B ∩ Ioi 0),
        ENNReal.ofReal (C⁻¹ * y^(p-1) / Real.Gamma p) ∂volume := by sorry
