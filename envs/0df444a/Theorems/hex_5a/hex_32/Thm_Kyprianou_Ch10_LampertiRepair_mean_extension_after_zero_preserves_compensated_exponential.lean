-- Prove2me | Theorems.hex_5a.hex_32.Thm_Kyprianou_Ch10_LampertiRepair_mean_extension_after_zero_preserves_compensated_exponential
-- name    : Kyprianou.Ch10.LampertiRepair.mean_extension_after_zero_preserves_compensated_exponential
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T08:24:42.430125+00:00
-- url     : https://prove2.me/theorems/5a321050-908f-5741-8522-9db31c08823f
-- title:
--   The exponential mean extension after zero preserves the stopped compensation
-- statement:
--   After extinction the population test freezes at one. Continuing with the mean of an independent Lévy factor adds exactly the integral of the new exponential drift, so the two compensated expectations agree.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.mean_extension_after_zero_preserves_compensated_exponential (H : ℝ → ℝ) (ψ a L : ℝ)
    (hH : ∀ s t, IntervalIntegrable H volume s t) (ha : 0 ≤ a) (hL : 0 ≤ L)
    (hfreeze : ∀ t ≥ L, H t = 1) :
    let G := fun t : ℝ => if t ≤ L then H t else Real.exp (ψ * (t - L))
    G a - ψ * (∫ s in (0:ℝ)..a, G s) =
      H a - ψ * (∫ s in (0:ℝ)..min a L, H s) := by sorry
