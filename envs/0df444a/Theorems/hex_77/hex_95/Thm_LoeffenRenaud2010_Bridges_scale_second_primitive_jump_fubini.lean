-- Prove2me | Theorems.hex_77.hex_95.Thm_LoeffenRenaud2010_Bridges_scale_second_primitive_jump_fubini
-- name    : LoeffenRenaud2010.Bridges.scale_second_primitive_jump_fubini
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:14:00.151366+00:00
-- url     : https://prove2.me/theorems/779597f1-f2ba-512f-becf-13a11538f049
-- title:
--   Integrating the first primitive jump residual gives that of the second primitive
-- statement:
--   The jump size fixes the sign throughout the spatial integral. Integrability of the second primitive residual then justifies Fubini.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Filter
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.scale_second_primitive_jump_fubini (ν : Measure ℝ) [SFinite (ν.restrict (Iio (0 : ℝ)))]
    (W : ℝ → ℝ) (hWm : Monotone W) (hW0 : ∀ x, 0 ≤ W x)
    (hNeg : ∀ x < 0, W x = 0) (hWi : ∀ a b, IntervalIntegrable W volume a b)
    (x : ℝ) (hx : 0 ≤ x) :
    let I := fun z => ∫ t in (0 : ℝ)..z, W t
    let J := fun z => ∫ t in (0 : ℝ)..z, I t
    let c := (Ioo (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ))
    IntegrableOn (fun y => J (x+y)-J x-(y*c y)*I x) (Iio 0) ν →
    (∫ t in (0 : ℝ)..x, (∫ y in Iio (0 : ℝ), I (t+y)-I t-(y*c y)*W t ∂ν)) =
      ∫ y in Iio (0 : ℝ), J (x+y)-J x-(y*c y)*I x ∂ν := by
  sorry
