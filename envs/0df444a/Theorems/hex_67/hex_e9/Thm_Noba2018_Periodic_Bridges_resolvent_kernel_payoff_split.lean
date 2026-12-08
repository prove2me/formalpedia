-- Prove2me | Theorems.hex_67.hex_e9.Thm_Noba2018_Periodic_Bridges_resolvent_kernel_payoff_split
-- name    : Noba2018.Periodic.Bridges.resolvent_kernel_payoff_split
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:31:19.264571+00:00
-- url     : https://prove2.me/theorems/67e97b8a-8dbc-5600-8de2-5ef27c703d07
-- title:
--   Resolvent kernel payoff split
-- statement:
--   The exact stated estimate used to control the high-rate periodic resolvent and its zero-barrier limit.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
open MeasureTheory Set
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.resolvent_kernel_payoff_split (V f : ℝ → ℝ) (θ x : ℝ) (hx : 0 ≤ x)
    (hVneg : ∀ y < 0, V y = 0)
    (hV : ContinuousOn V (Ici 0)) (hf : ContinuousOn f (Ici 0))
    (hTail : IntegrableOn (fun z : ℝ => Real.exp (-θ*z)*f z) (Ioi 0)) :
    let d (z : ℝ) := Real.exp (-θ*z)*V x - V (x-z)
    IntegrableOn (fun z => d z*f z) (Ici 0) ∧
      (∫ z in Ici (0:ℝ), d z*f z) =
        V x*(∫ z in Ioi (0:ℝ), Real.exp (-θ*z)*f z) -
        ∫ z in (0:ℝ)..x, V (x-z)*f z := by sorry
