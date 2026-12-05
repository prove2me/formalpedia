-- Prove2me | Theorems.hex_57.hex_8e.Thm_Kyprianou_Ch08_StageB_small_negative_jump_second_moment_local_integrability
-- name    : Kyprianou.Ch08.StageB.small_negative_jump_second_moment_local_integrability
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:40:18.195681+00:00
-- url     : https://prove2.me/theorems/578e5af3-aff7-55e6-9adc-2ca16b1aac79
-- title:
--   Compensated negative jumps with a second moment have locally integrable exponent quotient
-- statement:
--   For a sigma-finite reflected jump measure on nonnegative b with finite second moment, the integral over b of (exp(-b*v)-1+b*v)/v is interval integrable from zero to every positive endpoint.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Theorem 8.12 (zero-discount supporting result).

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Filter Function
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.small_negative_jump_second_moment_local_integrability (J : Measure ℝ) [SigmaFinite J]
    (hSupp : ∀ᵐ b ∂J, 0 ≤ b) (hSq : Integrable (fun b : ℝ => b^2) J) :
    ∀ u : ℝ, 0 < u →
      IntervalIntegrable (fun v : ℝ => ∫ b, (Real.exp (-b*v)-1+b*v)/v ∂J) volume 0 u := by sorry
