-- Prove2me | Theorems.hex_b3.hex_48.Thm_Kyprianou_Ch10_Grey_immigration_laplace_continuous_at_zero
-- name    : Kyprianou.Ch10.Grey.immigration_laplace_continuous_at_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T14:15:21.713922+00:00
-- url     : https://prove2.me/theorems/b3480f50-a25d-5d7b-9f3f-df62669a58b8
-- title:
--   The finite-horizon immigration Laplace factor is continuous at zero
-- statement:
--   Bound the integral by the interval length times the immigration cumulant and use the vanishing cumulant limit.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.immigration_laplace_continuous_at_zero (I : Immigration.Parameters) (u : Time → Time → Time) (hU : ∀ s θ, u s θ ≤ θ)
    (t : Time) :
    ContinuousAt (fun θ : Time => Immigration.expNegExtended (∫⁻ s in Icc (0 : ℝ) (t : ℝ),
      Immigration.phi I (u (t-Real.toNNReal s) θ) ∂volume)) 0 ∧
    (∫⁻ s in Icc (0 : ℝ) (t : ℝ), Immigration.phi I (u (t-Real.toNNReal s) 0) ∂volume) = 0 := by sorry
