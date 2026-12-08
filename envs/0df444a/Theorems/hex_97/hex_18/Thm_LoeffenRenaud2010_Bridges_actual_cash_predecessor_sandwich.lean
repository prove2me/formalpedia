-- Prove2me | Theorems.hex_97.hex_18.Thm_LoeffenRenaud2010_Bridges_actual_cash_predecessor_sandwich
-- name    : LoeffenRenaud2010.Bridges.actual_cash_predecessor_sandwich
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T14:59:48.637369+00:00
-- url     : https://prove2.me/theorems/97181c04-9f66-5fcd-bea7-cd54bc29037c
-- title:
--   The right-discounted dyadic cash is trapped by the exact Stieltjes cash
-- statement:
--   Sum the discount-factor sandwich across the Stieltjes cells and add the exact zero atom.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith

open MeasureTheory Set AvramDividend.Classical
open scoped ENNReal NNReal BigOperators
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_cash_predecessor_sandwich {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D) (w : Ω)
    (q h : ℝ) (hq : 0 ≤ q) (hh : 0 ≤ h)
    (u : ℕ → ℝ≥0) (hu : Monotone u) (hu0 : u 0 = 0)
    (k : ℕ) (hstep : ∀ i < k, (u (i+1):ℝ)-(u i:ℝ) ≤ h) :
    let μ := dividendMeasure D w
    let V := ∫⁻ t in Icc (0:ℝ) (u k:ℝ), ENNReal.ofReal (Real.exp (-q*t)) ∂μ
    let C := rightLimit D 0 w+∑ i ∈ Finset.range k,
      Real.exp (-q*(u (i+1):ℝ))*(rightLimit D (u (i+1)) w-rightLimit D (u i) w)
    Real.exp (-q*h)*V.toReal ≤ C ∧ C ≤ V.toReal := by
  sorry
