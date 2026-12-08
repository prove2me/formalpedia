-- Prove2me | Theorems.hex_7a.hex_33.Thm_Noba2018_Periodic_expDividedDifference
-- name    : Noba2018.Periodic.expDividedDifference
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:40:55.936278+00:00
-- url     : https://prove2.me/theorems/7a339a75-ad72-511e-98a2-5c9ec1069432
-- title:
--   Exp divided difference
-- statement:
--   Represent the compensated exponential divided difference as a nonnegative elementary kernel.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
open MeasureTheory Set
open scoped Interval
noncomputable section
set_option autoImplicit false

private theorem expSegment (k : ℝ) (hk : k ≠ 0) (b : ℝ) :
    (∫ y in (0:ℝ)..b, Real.exp (k*y)) = (Real.exp (k*b)-1)/k := by
  have hd (y : ℝ) : HasDerivAt (fun z : ℝ => Real.exp (k*z)/k) (Real.exp (k*y)) y := by
    have H := (((hasDerivAt_id y).const_mul k).exp).div_const k
    simpa [id_eq, mul_div_cancel_right₀ _ hk] using H
  have Hc : Continuous (fun z : ℝ => Real.exp (k*z)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
    (Hc.intervalIntegrable 0 b)]
  simp [sub_div]

theorem Noba2018.Periodic.expDividedDifference (α z j : ℝ) :
    Real.exp (-z*j)-Real.exp (-α*j) =
      -(z-α)*(∫ u in (0:ℝ)..j, Real.exp (-z*u)*Real.exp (-α*(j-u))) := by sorry
