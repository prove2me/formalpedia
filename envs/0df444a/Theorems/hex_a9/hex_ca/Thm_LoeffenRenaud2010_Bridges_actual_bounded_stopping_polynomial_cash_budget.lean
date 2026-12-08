-- Prove2me | Theorems.hex_a9.hex_ca.Thm_LoeffenRenaud2010_Bridges_actual_bounded_stopping_polynomial_cash_budget
-- name    : LoeffenRenaud2010.Bridges.actual_bounded_stopping_polynomial_cash_budget
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T14:59:35.992731+00:00
-- url     : https://prove2.me/theorems/a9cab910-7b0a-58db-954a-623157cc2f63
-- title:
--   The actual bounded stopped cash budget for a finite exponential candidate
-- statement:
--   Pass exact signed grid budgets to the dyadic limit, leaving the dividend frozen in the terminal crossing cell.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_bounded_stopping_polynomial_cash_budget {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous]
    (X : SpectrallyNegativeLevy P 𝓕)
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q x B α ε : ℝ) (hq : 0 < q) (hx : 0 ≤ x) (hxB : x ≤ B)
    (hα : 0 ≤ α) (hε : 0 ≤ ε)
    (D : ℝ≥0 → Ω → ℝ) (hD : LoeffenRenaud2010.admissible X x D)
    (T : ℝ≥0) (hT : 0 < T) (σ : Ω → ℝ≥0)
    (hσ : IsStoppingTime 𝓕 (fun z => (σ z : WithTop ℝ≥0)))
    (hsT : ∀ z, σ z ≤ T) (hsR : ∀ z, (σ z : ℝ≥0∞) ≤ ruinTime X x D z)
    (hPre : ∀ z t, t < σ z → x+X.X t z ≤ B)
    (N : ℕ) (c : ℕ → ℝ) :
    let f := fun z => ∑ i ∈ Finset.range N, c i * Real.exp ((i : ℝ)*z)
    (∀ z ∈ Icc 0 B, α ≤ deriv f z ∧ X.generator f z-q*f z ≤ ε) →
    let Cash := fun z =>
      (∫⁻ t in paymentTimes (ruinTime X x D z) ∩
        {t | t < (σ z : ℝ) ∨ t = 0},
        ENNReal.ofReal (Real.exp (-(q*t))) ∂(dividendMeasure D z)).toReal
    let V := fun z => Real.exp (-q*(σ z : ℝ)) * f
      (if σ z = 0 then x-rightLimit D 0 z else riskProcess X x D (σ z) z)
    Integrable Cash P ∧ Integrable V P ∧
      α * (∫ z, Cash z ∂P) + (∫ z, V z ∂P) ≤ f x+ε*(T:ℝ) := by
  sorry
