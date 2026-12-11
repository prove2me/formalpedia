-- Prove2me | Theorems.hex_74.hex_02.Thm_Loeffen2008_Bridges_finiteGridDividendBudget
-- name    : Loeffen2008.Bridges.finiteGridDividendBudget
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T23:57:01.010825+00:00
-- url     : https://prove2.me/theorems/74024997-461e-515b-a7b2-9149725d2331
-- title:
--   Finite-grid cash and residual-budget inequality for any admissible dividend strategy
-- statement:
--   For an admissible strategy, condition on each live grid reserve. Use the aged unrestricted source increment to finance the next dividend and residual value, and telescope the resulting inequalities.
-- source:
--   Loeffen (2008), Lemma 4; https://arxiv.org/abs/0811.1862

import Mathlib
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false
universe u

theorem Loeffen2008.Bridges.finiteGridDividendBudget {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x δ B : ℝ) (hx : 0 ≤ x) (hδ : 0 < δ) (hB : x+δ ≤ B)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissible X x D)
    (hRad : Adapted 𝓕 (rightLimit D))
    (hRuin : ∀ t : ℝ≥0, MeasurableSet[𝓕 t] {ω | (t : ℝ≥0∞) < ruinTime X x D ω})
    (n : ℕ) (u : ℕ → ℝ≥0) (hu : Monotone u) (hu0 : u 0 = 0)
    (d e : ℕ → ℝ≥0∞) (hd0 : d 0 = 1) (α : ℝ≥0∞)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (hSlope : ∀ y z : ℝ, y ∈ Icc δ B → z ∈ Icc δ B → y ≤ z →
      α*ENNReal.ofReal (z-y)+f y ≤ f z)
    (hStep : ∀ i < n, ∀ y ∈ Icc δ B,
      d (i+1)*(∫⁻ w, f (y+X.X (u (i+1)-u i) w) ∂P) ≤ d i*f y+e i) :
    let live := fun i : ℕ => {ω | ∀ j ≤ i, (u j : ℝ≥0∞) < ruinTime X x D ω ∧
      x+δ+X.X (u j) ω ≤ B}
    (∫⁻ ω, α*ENNReal.ofReal (rightLimit D 0 ω) + ∑ i ∈ Finset.range n,
      if ω ∈ live (i+1) then d (i+1)*
        (α*ENNReal.ofReal (rightLimit D (u (i+1)) ω-rightLimit D (u i) ω)) else 0 ∂P) ≤
      f (x+δ) + ∑ i ∈ Finset.range n, e i := by sorry
