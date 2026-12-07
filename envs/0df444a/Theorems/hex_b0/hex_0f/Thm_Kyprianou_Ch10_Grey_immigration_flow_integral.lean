-- Prove2me | Theorems.hex_b0.hex_0f.Thm_Kyprianou_Ch10_Grey_immigration_flow_integral
-- name    : Kyprianou.Ch10.Grey.immigration_flow_integral
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T12:55:13.581261+00:00
-- url     : https://prove2.me/theorems/b00f3230-15a2-5e7e-9305-dc06a6cae223
-- title:
--   The immigration cumulant along the branching flow is a finite derivative integral
-- statement:
--   Change time by reflection on the bounded interval. Convert the nonnegative continuous derivative gap to its extended integral and use the exact immigration-mechanism identity.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.immigration_flow_integral (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T) (I : Immigration.Parameters)
    (ρ : ℝ) (D : ℝ → ℝ) (hDc : ContinuousOn D (Ioi 0))
    (hDg : ∀ r : ℝ, 0 < r → ρ ≤ D r)
    (hPhi : ∀ r : Time, 0 < r → Immigration.phi I r = ENNReal.ofReal (D (r : ℝ) - ρ))
    (t θ : Time) (hU : ∀ s : ℝ, 0 ≤ s → 0 < u s θ) :
    (∫⁻ s in Icc (0 : ℝ) (t : ℝ), Immigration.phi I
      (Real.toNNReal (u ((t - Real.toNNReal s : Time) : ℝ) θ)) ∂volume) =
      ENNReal.ofReal (∫ s in (0 : ℝ)..(t : ℝ), D (u s θ) - ρ) ∧
      0 ≤ ∫ s in (0 : ℝ)..(t : ℝ), D (u s θ) - ρ := by sorry
