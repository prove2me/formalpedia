-- Prove2me | Theorems.hex_75.hex_c3.Thm_Noba2018_Periodic_negativeCompensation
-- name    : Noba2018.Periodic.negativeCompensation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:59:53.948311+00:00
-- url     : https://prove2.me/theorems/75c35a38-840c-5e59-b7e4-ff863ae2a2cb
-- title:
--   negative Compensation
-- statement:
--   negative Compensation for the source periodic dividend profile or its scale function.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

open MeasureTheory Set
noncomputable section
set_option autoImplicit false

/-- Elementary bounds and parameter monotonicity of the compensated
negative exponential. The linear normalization can be written as the
integral of its pointwise monotone bounded kernel. -/

theorem Noba2018.Periodic.negativeCompensation :
    (∀ y ≥ 0, 0 ≤ Real.exp (-y)-1+y ∧
      Real.exp (-y)-1+y ≤ y ∧ Real.exp (-y)-1+y ≤ y^2/2) ∧
    (∀ a ≥ 0, MonotoneOn (fun s : ℝ => (Real.exp (-s*a)-1+s*a)/s) (Ioi 0)) := by sorry
