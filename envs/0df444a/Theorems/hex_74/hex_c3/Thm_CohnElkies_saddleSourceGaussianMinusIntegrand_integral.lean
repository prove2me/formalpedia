-- Prove2me | Theorems.hex_74.hex_c3.Thm_CohnElkies_saddleSourceGaussianMinusIntegrand_integral
-- name    : CohnElkies.saddleSourceGaussianMinusIntegrand_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:58.09238+00:00
-- url     : https://prove2.me/theorems/74c3311b-6ef1-45d9-b5b7-aa681aaf1e2c
-- title:
--   CohnElkies.saddleSourceGaussianMinusIntegrand_integral
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | SpherePacking | external Lean 4.33.1 validation; bundle SHA256 ecca43e9570778e44777003bd5984d4ec94cd395fce5324c69b88ac50ad79ed2

import Mathlib
import Definitions.hex_6a.hex_34.Def_SpherePacking
set_option autoImplicit true
open CohnElkies
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
noncomputable section
open Filter Set MeasureTheory intervalIntegral
open scoped ContDiff FourierTransform Interval RealInnerProductSpace
  SchwartzMap Topology

theorem CohnElkies.saddleSourceGaussianMinusIntegrand_integral
    (ε ℓ u : ℝ) :
    (∫ T : ℝ, saddleSourceGaussianMinusIntegrand ε ℓ u T) =
      (Real.sqrt
        (Real.pi /
          (ℓ * saddleSourceGaussianVariance ε ℓ u / 2)) : ℂ) *
        minusPolynomial ε (Complex.I * (u : ℂ)) := by sorry
