-- Prove2me | Theorems.hex_72.hex_e9.Thm_LoeffenRenaud2010_Bridges_actual_dyadic_cash_and_terminal_limits
-- name    : LoeffenRenaud2010.Bridges.actual_dyadic_cash_and_terminal_limits
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T14:59:35.496699+00:00
-- url     : https://prove2.me/theorems/72e9b30f-9893-595b-857f-5141528e87d1
-- title:
--   The exact discounted dyadic cash and terminal payoffs converge in expectation
-- statement:
--   Use the right endpoint cash bounds, strict prefix limit, and the original frozen last-cell term limit.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_dyadic_cash_and_terminal_limits {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous]
    (X : SpectrallyNegativeLevy P 𝓕)
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q x B α : ℝ) (hq : 0 < q) (hx : 0 ≤ x) (hxB : x ≤ B)
    (hα : 0 ≤ α)
    (D : ℝ≥0 → Ω → ℝ) (hD : LoeffenRenaud2010.admissible X x D)
    (T : ℝ≥0) (hT : 0 < T) (σ : Ω → ℝ≥0)
    (hσ : IsStoppingTime 𝓕 (fun z => (σ z : WithTop ℝ≥0)))
    (hsT : ∀ z, σ z ≤ T) (hsR : ∀ z, (σ z : ℝ≥0∞) ≤ ruinTime X x D z)
    (hPre : ∀ z t, t < σ z → x+X.X t z ≤ B)
    (N : ℕ) (c : ℕ → ℝ) :
    let f := fun z => ∑ i ∈ Finset.range N, c i * Real.exp ((i : ℝ)*z)
    let Cash := fun z =>
      (∫⁻ t in paymentTimes (ruinTime X x D z) ∩
        {t | t < (σ z : ℝ) ∨ t = 0},
        ENNReal.ofReal (Real.exp (-(q*t))) ∂(dividendMeasure D z)).toReal
    let V := fun z => Real.exp (-q*(σ z : ℝ)) * f
      (if σ z = 0 then x-rightLimit D 0 z else riskProcess X x D (σ z) z)
    let u := fun n i : ℕ => (i:ℝ≥0)/(2:ℝ≥0)^n*T
    let m := fun n w => Nat.ceil (((σ w/T : ℝ≥0):ℝ)*(2:ℝ)^n)
    let F := fun n w => α*rightLimit D 0 w+
      ∑ i ∈ Finset.range (m n w-1), α*(Real.exp (-q*(u n (i+1):ℝ)) *
        (rightLimit D (u n (i+1)) w-rightLimit D (u n i) w))
    let G := fun n w => if m n w = 0 then
      Real.exp (-q*(u n 0:ℝ))*f (x+X.X (u n 0) w-rightLimit D (u n 0) w)
      else Real.exp (-q*(u n (m n w):ℝ))*f
        (x+X.X (u n (m n w)) w-rightLimit D (u n (m n w-1)) w)
    Integrable Cash P ∧ Integrable V P ∧
      (∀ n, Integrable (F n) P ∧ Integrable (G n) P) ∧
      Tendsto (fun n => ∫ w, F n w ∂P) atTop (𝓝 (α*(∫ w, Cash w ∂P))) ∧
      Tendsto (fun n => ∫ w, G n w ∂P) atTop (𝓝 (∫ w, V w ∂P)) := by
  sorry
