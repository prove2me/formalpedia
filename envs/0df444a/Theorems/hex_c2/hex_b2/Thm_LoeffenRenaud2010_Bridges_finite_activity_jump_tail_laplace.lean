-- Prove2me | Theorems.hex_c2.hex_b2.Thm_LoeffenRenaud2010_Bridges_finite_activity_jump_tail_laplace
-- name    : LoeffenRenaud2010.Bridges.finite_activity_jump_tail_laplace
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T09:18:52.817334+00:00
-- url     : https://prove2.me/theorems/c2b2520e-45d7-57dc-aec9-9213496302a9
-- title:
--   Laplace transform of a finite negative jump tail
-- statement:
--   Use Fubini to turn the spatial tail integral into the exponential kernel divided by the transform parameter.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

open MeasureTheory Set intervalIntegral
open scoped ENNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.finite_activity_jump_tail_laplace (ν : Measure ℝ) [IsFiniteMeasure ν] (θ : ℝ) (hθ : 0 < θ) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-θ*x) * (ν (Iio (-x))).toReal) =
    ∫ y in Iio (0 : ℝ), (1 - Real.exp (θ*y))/θ ∂ν := by
  sorry
