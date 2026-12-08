-- Prove2me | Theorems.hex_d7.hex_69.Thm_Noba2018_Periodic_exponentialPrimitive
-- name    : Noba2018.Periodic.exponentialPrimitive
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:55:22.277057+00:00
-- url     : https://prove2.me/theorems/d769ef75-8957-5804-b667-72a31998553c
-- title:
--   exponential Primitive
-- statement:
--   exponential Primitive for the source periodic dividend profile or its scale function.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

open MeasureTheory Set
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.exponentialPrimitive (c y : ℝ) (hc : c ≠ 0) :
    (∫ s in (0 : ℝ)..y, Real.exp (c*s)) = (Real.exp (c*y)-1)/c := by sorry
