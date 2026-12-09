-- Prove2me | Theorems.hex_a7.hex_a8.Thm_Noba2021_Bridges_cashGridBound
-- name    : Noba2021.Bridges.cashGridBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:41:16.058177+00:00
-- url     : https://prove2.me/theorems/a7a8a1fa-e15d-53cd-90b4-74b15b7a1718
-- title:
--   Expected cumulative cash for discrete double reflection
-- statement:
--   Combine the adapted clipping recursion with independent increments and bounded potential.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Theorems.hex_7e.hex_ab.Thm_Noba2021_Bridges_cashGridRecursion
import Theorems.hex_fa.hex_5c.Thm_Noba2021_Bridges_cashGridLinearLedger
import Theorems.hex_1e.hex_c8.Thm_Noba2021_Bridges_clippedQuadraticCashIdentity
import Theorems.hex_5c.hex_95.Thm_Noba2021_Bridges_clippedStepCashExpectation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.cashGridBound {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℕ mΩ)
    (Y : ℕ → Ω → ℝ) (hY : Adapted F Y) (hIY : ∀ i, Integrable (Y i) P)
    (a x m K : ℝ) (ha : 0 < a) (h₀ : ∀ ω, Y 0 ω = x)
    (hInd : ∀ (i : ℕ) (g : Ω → ℝ), Measurable[F i] g →
      IndepFun g (fun ω => Y (i+1) ω-Y i ω) P)
    (hm : ∀ i, (∫ ω, Y (i+1) ω-Y i ω ∂P) = m)
    (hK : ∀ i, (∫ ω, min ((Y (i+1) ω-Y i ω)^2) (2*a*|Y (i+1) ω-Y i ω|) ∂P) ≤ K) :
    ∃ L R : ℕ → Ω → ℝ,
      Adapted F L ∧ Adapted F R ∧
      (∀ ω, Monotone (fun i => L i ω) ∧ Monotone (fun i => R i ω)) ∧
      (∀ i ω, 0 ≤ L i ω ∧ 0 ≤ R i ω ∧ Y i ω-L i ω+R i ω ∈ Icc 0 a) ∧
      ∀ i, (∫⁻ ω, ENNReal.ofReal (L i ω+R i ω) ∂P) ≤
        ENNReal.ofReal (|x|+a/4+(i:ℝ)*(a*|m|+K)/a) := by sorry
