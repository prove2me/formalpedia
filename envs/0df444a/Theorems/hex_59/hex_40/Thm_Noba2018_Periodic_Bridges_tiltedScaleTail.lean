-- Prove2me | Theorems.hex_59.hex_40.Thm_Noba2018_Periodic_Bridges_tiltedScaleTail
-- name    : Noba2018.Periodic.Bridges.tiltedScaleTail
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:00:05.059218+00:00
-- url     : https://prove2.me/theorems/59408811-b8ad-5f32-8f9a-f3a71c670c6d
-- title:
--   The tilted scale is an exponential tail integral
-- statement:
--   A normalized exponentially weighted scale integral yields the exponential-tail formula for the tilted scale.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.tiltedScaleTail (W : ℝ → ℝ) (r θ : ℝ) (hr : 0 < r)
    (hneg : ∀ y < 0, W y = 0)
    (hI : IntegrableOn (fun y : ℝ => Real.exp (-θ*y)*W y) (Ioi 0))
    (hL : (∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*W y) = r⁻¹) :
    ∀ x : ℝ,
      (if x < 0 then Real.exp (θ*x) else
        Real.exp (θ*x) - r*(∫ y in (0:ℝ)..x, Real.exp (θ*(x-y))*W y)) =
        r*(∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*W (x+y)) := by sorry
