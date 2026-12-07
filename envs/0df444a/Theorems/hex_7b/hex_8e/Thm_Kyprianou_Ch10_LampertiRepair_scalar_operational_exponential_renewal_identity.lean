-- Prove2me | Theorems.hex_7b.hex_8e.Thm_Kyprianou_Ch10_LampertiRepair_scalar_operational_exponential_renewal_identity
-- name    : Kyprianou.Ch10.LampertiRepair.scalar_operational_exponential_renewal_identity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T08:17:47.448598+00:00
-- url     : https://prove2.me/theorems/7b8e4712-8a0d-521f-a834-ab5c24a10684
-- title:
--   An integrated constant-coefficient renewal equation yields an exponential law
-- statement:
--   Continuity follows from the integral. The integrating factor has zero right derivative and is constant on every finite interval.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.scalar_operational_exponential_renewal_identity (F : ℝ → ℝ) (a ψ : ℝ)
    (hM : StronglyMeasurable F) (hI : ∀ s t, IntervalIntegrable F volume s t)
    (hR : ∀ t ≥ a, F t - F a = ψ * ∫ s in a..t, F s)
    (b : ℝ) (hab : a ≤ b) :
    F b = Real.exp (ψ * (b-a)) * F a := by sorry
