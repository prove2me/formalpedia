-- Prove2me | Theorems.hex_88.hex_34.Thm_Kyprianou_Ch10_LampertiRepair_compensated_history_test_implies_exponential_history_law
-- name    : Kyprianou.Ch10.LampertiRepair.compensated_history_test_implies_exponential_history_law
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T09:58:15.683859+00:00
-- url     : https://prove2.me/theorems/8834841d-d875-5fd4-b965-39f44d78228d
-- title:
--   A compensated test on the earlier history determines the exponential expectation
-- statement:
--   Fubini turns the compensated test into a scalar Volterra equation on each earlier event, whose unique solution is exponential.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open MeasureTheory Set Filter
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.compensated_history_test_implies_exponential_history_law {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (H : ℝ × Ω → ℝ) (hH : Measurable H) (A : Set Ω)
    (a b ψ : ℝ) (hab : a ≤ b)
    (hJ : ∀ s t : ℝ, Integrable H ((volume.restrict (Ioc s t)).prod (P.restrict A)))
    (hEach : ∀ s : ℝ, Integrable (fun w => H (s,w)) (P.restrict A))
    (hTest : ∀ s ≥ a,
      (∫ w in A, H (s,w) - ψ * (∫ t in a..s, H (t,w)) ∂P) =
        ∫ w in A, H (a,w) ∂P) :
    (∫ w in A, H (b,w) ∂P) =
      Real.exp (ψ * (b-a)) * ∫ w in A, H (a,w) ∂P := by sorry
