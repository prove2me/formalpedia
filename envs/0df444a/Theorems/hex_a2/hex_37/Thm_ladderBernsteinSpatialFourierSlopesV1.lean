-- Prove2me | Theorems.hex_a2.hex_37.Thm_ladderBernsteinSpatialFourierSlopesV1
-- name    : ladderBernsteinSpatialFourierSlopesV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T18:32:21.977685+00:00
-- url     : https://prove2.me/theorems/a23767a6-9d79-5b45-801e-d35c44156119
-- title:
--   The two Fourier boundary slopes of a killed Bernstein exponent
-- statement:
--   The positive and negative imaginary-axis linear limits of a killed Bernstein exponent are determined by its drift.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.6(i).

import Theorems.hex_17.hex_06.Thm_killedLadderFourierJumpRateIsSublinearV1
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped Topology
set_option autoImplicit false

theorem ladderBernsteinSpatialFourierSlopesV1
    (κ : ℂ → ℂ) (η d : ℝ) (ν : Measure ℝ)
    (hν : Integrable (fun x : ℝ => min (1:ℝ) |x|) (ν.restrict (Ioi 0)))
    (hκ : ∀ z : ℂ, 0 ≤ z.re → κ z = (η:ℂ) +
      ((d:ℂ)*z + ∫ x in Ioi (0:ℝ), (1-Complex.exp (-z*(x:ℂ))) ∂ν)) :
    Tendsto (fun θ : ℝ => κ (-Complex.I*(θ:ℂ)) / (θ:ℂ)) atTop
      (𝓝 (-Complex.I*(d:ℂ))) ∧
    Tendsto (fun θ : ℝ => κ (Complex.I*(θ:ℂ)) / (θ:ℂ)) atTop
      (𝓝 (Complex.I*(d:ℂ))) := by sorry
