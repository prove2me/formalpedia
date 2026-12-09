-- Prove2me | Theorems.hex_a5.hex_54.Thm_Renaud2019_Parisian_Bridges_occupationDiscountDerivative
-- name    : Renaud2019.Parisian.Bridges.occupationDiscountDerivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:48:50.819074+00:00
-- url     : https://prove2.me/theorems/a554fa08-b978-5f88-9fe1-4fa3fb68826d
-- title:
--   Derivative of the actual occupation discount
-- statement:
--   Express the occupation time as the Lebesgue integral of the negative-reserve indicator. Lebesgue differentiation and the exponential chain rule yield exactly the state-dependent killing-rate derivative of the Parisian discount almost everywhere.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

open scoped Classical in

theorem Renaud2019.Parisian.Bridges.occupationDiscountDerivative {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hU : Measurable (fun t => U t ω)) (p q : ℝ) :
    let A (t : ℝ) := (negativeOccupation U t.toNNReal ω).toReal
    let B (t : ℝ) := Real.exp (-q*t-p*A t)
    (∀ t : ℝ, A t = ∫ s in (0:ℝ)..t,
      if 0 < s ∧ U s.toNNReal ω < 0 then (1:ℝ) else 0) ∧
    ∀ᵐ t : ℝ ∂volume, 0 < t →
      HasDerivAt B (-(q+(if U t.toNNReal ω < 0 then p else 0))*B t) t := by sorry
