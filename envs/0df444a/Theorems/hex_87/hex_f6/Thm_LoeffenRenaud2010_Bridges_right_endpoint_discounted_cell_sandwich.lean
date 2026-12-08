-- Prove2me | Theorems.hex_87.hex_f6.Thm_LoeffenRenaud2010_Bridges_right_endpoint_discounted_cell_sandwich
-- name    : LoeffenRenaud2010.Bridges.right_endpoint_discounted_cell_sandwich
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T15:24:40.454253+00:00
-- url     : https://prove2.me/theorems/87f6d977-73b2-5aab-a77d-6abc0db12375
-- title:
--   Right endpoint discounting approximates the true discounted Stieltjes cell
-- statement:
--   On each cell the discount overstates its right endpoint by at most the exponential grid factor.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.right_endpoint_discounted_cell_sandwich (μ : Measure ℝ) (q a b h : ℝ) (hq : 0 ≤ q)
    (hab : a ≤ b) (hb : b-a ≤ h) :
    let V := ∫⁻ t in Ioc a b, ENNReal.ofReal (Real.exp (-q*t)) ∂μ
    let C := ENNReal.ofReal (Real.exp (-q*b)) * μ (Ioc a b)
    ENNReal.ofReal (Real.exp (-q*h))*V ≤ C ∧ C ≤ V := by
  sorry
