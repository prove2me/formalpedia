-- Prove2me | Theorems.hex_82.hex_d4.Thm_Noba2018_Periodic_Bridges_integrate_restarted_cash
-- name    : Noba2018.Periodic.Bridges.integrate_restarted_cash
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:56:12.942514+00:00
-- url     : https://prove2.me/theorems/82d4be43-317d-5034-b0b4-54a9c1cf25fe
-- title:
--   Integrate restarted cash using the joint stopped path law
-- statement:
--   Integrate restarted cash using the joint stopped path law.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic
open MeasureTheory Set
open scoped NNReal ENNReal _root_.Classical
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.integrate_restarted_cash {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    (P : Measure Ω) (ν : Measure Z) [SFinite ν] (K : Measure ℝ)
    (H : Ω → ℝ≥0 × ℝ × Bool) (Y : Ω → Z) (hmH : Measurable H) (hmY : Measurable Y)
    (hP : P.map (fun w => (H w,Y w)) = (P.map H).prod ν)
    (q b : ℝ)
    (hK : ∀ F : ℝ → ℝ≥0∞, Measurable F →
      (∫⁻ y, F y ∂K) = ∫⁻ w, (if (H w).2.2 then ENNReal.ofReal (Real.exp (-q*((H w).1 : ℝ))) else 0) *
        F (H w).2.1 ∂P)
    (G : ℝ × Z → ℝ≥0∞) (hmG : Measurable G) :
    (∫⁻ w, (if (H w).2.2 then ENNReal.ofReal (Real.exp (-q*((H w).1 : ℝ))) else 0) *
        G (min b (H w).2.1,Y w) ∂P) =
      ∫⁻ y, (∫⁻ z, G (min b y,z) ∂ν) ∂K := by sorry
