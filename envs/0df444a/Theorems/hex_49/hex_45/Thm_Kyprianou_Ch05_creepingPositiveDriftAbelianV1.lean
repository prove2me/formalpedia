-- Prove2me | Theorems.hex_49.hex_45.Thm_Kyprianou_Ch05_creepingPositiveDriftAbelianV1
-- name    : Kyprianou.Ch05.creepingPositiveDriftAbelianV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:36:08.248102+00:00
-- url     : https://prove2.me/theorems/4945c95b-4ef5-4429-aaf5-885d43747de7
-- title:
--   creepingPositiveDriftAbelianV1
-- statement:
--   Divide the positive drift by the normalised exponent and use its nonzero limit.
-- source:
--   Kyprianou (2006), Chapter 5, Lemmas 5.10–5.11

import Mathlib
open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.creepingPositiveDriftAbelianV1
    (p Phi : ℝ → ℝ) (d : ℝ) (hd : 0 < d)
    (hSlope : Tendsto (fun θ : ℝ => Phi θ / θ) atTop (nhds d))
    (hLaplace : ∀ θ : ℝ, 0 < θ →
      (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (p x) *
        ENNReal.ofReal (Real.exp (-θ * x))).toReal = d / Phi θ) :
    Tendsto (fun θ : ℝ => θ *
      (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (p x) *
        ENNReal.ofReal (Real.exp (-θ * x))).toReal) atTop (nhds 1) := by sorry
