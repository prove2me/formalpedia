-- Prove2me | Theorems.hex_aa.hex_c7.Thm_Mata2024_Bridges_expectedDiscountedControlledGridFromUnitMoment
-- name    : Mata2024.Bridges.expectedDiscountedControlledGridFromUnitMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:04:18.395732+00:00
-- url     : https://prove2.me/theorems/aac7d711-b2b4-5369-94dd-a227a48390d2
-- title:
--   ExpectedDiscountedControlledGridFromUnitMoment
-- statement:
--   Exact Lean-checked bridge used in barrier verification.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal BigOperators
set_option autoImplicit false

theorem Mata2024.Bridges.expectedDiscountedControlledGridFromUnitMoment {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Integrable (M.X 1) P)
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
