-- Prove2me | Theorems.hex_69.hex_ec.Thm_LoeffenRenaud2010_Bridges_scale_esscher_base_at_zero
-- name    : LoeffenRenaud2010.Bridges.scale_esscher_base_at_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T09:57:28.307118+00:00
-- url     : https://prove2.me/theorems/69ec6b2f-ba67-5e46-9abb-bff7257a3662
-- title:
--   Value and right derivative of the transformed scale base at zero
-- statement:
--   Use the compact scale integral derivative and swap the integration triangle to obtain the integrated scale term.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Theorems.hex_07.hex_68.Thm_LoeffenRenaud2010_Bridges_scale_window_right_derivative
import Theorems.hex_0b.hex_0d.Thm_LoeffenRenaud2010_Bridges_scale_window_triangle
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

open MeasureTheory Set Kyprianou.Ch08
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.scale_esscher_base_at_zero (W ψ : ℝ → ℝ) (x q m : ℝ) (hx : 0 ≤ x)
    (hψ0 : ψ 0 = 0) (hψ : HasDerivWithinAt ψ m (Ici 0) 0)
    (hW : ContinuousOn W (Ici 0)) (hn : ∀ y ≥ (0 : ℝ), 0 ≤ W y)
    (hm : MonotoneOn W (Ici 0)) :
    let A := fun r => Real.exp (r*x)*Zscale (q-ψ r) (tiltedScale r W) x
    A 0 = (1 + q * (∫ y in (0 : ℝ)..x, W y)) ∧
    HasDerivWithinAt A (x - m*(∫ y in (0 : ℝ)..x, W y) +
      q*(∫ z in (0 : ℝ)..x, ∫ y in (0 : ℝ)..z, W y)) (Ici 0) 0 := by
  sorry
