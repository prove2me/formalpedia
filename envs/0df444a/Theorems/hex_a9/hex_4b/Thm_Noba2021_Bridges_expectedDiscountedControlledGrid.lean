-- Prove2me | Theorems.hex_a9.hex_4b.Thm_Noba2021_Bridges_expectedDiscountedControlledGrid
-- name    : Noba2021.Bridges.expectedDiscountedControlledGrid
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:36:35.143138+00:00
-- url     : https://prove2.me/theorems/a94bb939-8664-5a76-8a99-964abea0fd70
-- title:
--   Exact discounted controlled generator ledger in expectation on a finite grid
-- statement:
--   Combine actual-cash one-step equality, the bounded uniform discounted generator approximation, and finite telescoping.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_00.hex_4e.Thm_Noba2021_Bridges_discountedControlledGridTelescopes
import Theorems.hex_58.hex_40.Thm_Noba2021_Bridges_controlledGridStepExact
import Theorems.hex_7e.hex_bf.Thm_Noba2021_Bridges_admissibleFiniteCashIntegrable
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal BigOperators
set_option autoImplicit false

theorem Noba2021.Bridges.expectedDiscountedControlledGrid {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (q x β : ℝ) (hq : 0≤q) (π : Policy Ω) (hπ : Admissible M q x π)
    (w g : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w) (hg : Measurable g)
    (A d : ℝ) (hd : 0≤d) (hA : ∀ᵐ ω ∂P, ∀ t, reserve M x π t ω∈Icc 0 A)
    (δ : ℝ≥0) (N : ℕ)
    (hFree : ∀ s : ℝ≥0, Integrable (fun ω => ∫ z,w (reserve M x π s ω+M.X δ z) ∂P) P)
    (hgB : ∃ K : ℝ, ∀ y∈Icc (0:ℝ) A, |g y|≤K)
    (hApprox : ∀ y∈Icc (0:ℝ) A,
      |Real.exp (-q*(δ:ℝ))*(∫ z, w (y+M.X δ z) ∂P)-w y-(δ:ℝ)*g y|≤(δ:ℝ)*d) :
    let t (i : ℕ) := (i:ℝ≥0)*δ
    let V (s : ℝ≥0) := reserve M x π s
    let b (i : ℕ) := Real.exp (-q*(t i:ℝ))
    let l (i : ℕ) (ω : Ω) := π.L (t (i+1)) ω-π.L (t i) ω
    let r (i : ℕ) (ω : Ω) := π.R (t (i+1)) ω-π.R (t i) ω
    let C₀ (i : ℕ) (ω : Ω) :=
      w (V (t (i+1)) ω)-w (V (t (i+1)) ω+l i ω-r i ω)+l i ω-β*r i ω
    |b N*(∫ ω,w (V (t N) ω) ∂P)-(∫ ω,w (V 0 ω) ∂P)
      + (∑ i ∈ Finset.range N,b (i+1)*((∫ ω,l i ω ∂P)-β*(∫ ω,r i ω ∂P)))
      - (δ:ℝ)*(∑ i ∈ Finset.range N,b i*(∫ ω,g (V (t i) ω) ∂P))
      - (∑ i ∈ Finset.range N,b (i+1)*(∫ ω,C₀ i ω ∂P))|≤(N:ℝ)*(δ:ℝ)*d := by sorry
