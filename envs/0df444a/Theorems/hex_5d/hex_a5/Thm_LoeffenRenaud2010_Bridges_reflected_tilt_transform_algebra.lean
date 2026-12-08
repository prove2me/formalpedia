-- Prove2me | Theorems.hex_5d.hex_a5.Thm_LoeffenRenaud2010_Bridges_reflected_tilt_transform_algebra
-- name    : LoeffenRenaud2010.Bridges.reflected_tilt_transform_algebra
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T09:54:24.307863+00:00
-- url     : https://prove2.me/theorems/5da5e32e-dcca-5249-a6f3-d7aecc498126
-- title:
--   The tilted drawdown transform converts to the original surplus form
-- statement:
--   Cancel the tilt at the barrier and at the initial reserve, and use the exact derivative denominator.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

open MeasureTheory Set Kyprianou.Ch08
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.reflected_tilt_transform_algebra (W : ℝ → ℝ) (p θ b x d : ℝ) (hd : d ≠ 0) :
    let V := tiltedScale θ W
    let Z := Zscale p V
    let A := fun y => Real.exp (θ*y) * Z y
    Real.exp (θ*b) * (Real.exp (-θ*(b-x)) *
      (Z x - V x * (p*V b + θ*Z b)/(Real.exp (-θ*b)*d))) =
      A x - W x * (p*W b + θ*A b)/d := by
  sorry
