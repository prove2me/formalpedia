-- Prove2me | Theorems.hex_73.hex_d3.Thm_KLP2012_Bridges_finiteRateMeshBound
-- name    : KLP2012.Bridges.finiteRateMeshBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:49:48.059543+00:00
-- url     : https://prove2.me/theorems/73d3928d-d536-5390-b967-cdf3a6e03b5b
-- title:
--   Finite-grid bound for the stopped controlled-rate value
-- statement:
--   Sum the one-step bounds up to the ceiling stopping index and telescope the discounted nonnegative value.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical KLP2012 Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.finiteRateMeshBound {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x δ q ε : ℝ) (hδ : 0 ≤ δ) (hq : 0 ≤ q) (hε : 0 ≤ ε)
    (l : ℝ≥0 → Ω → ℝ) (hl : AdmissibleRate X x δ l)
    (f : ℝ → ℝ) (hf : Differentiable ℝ f) (B M L : ℝ) (hL0 : 0 ≤ L)
    (hf0 : ∀ y,0 ≤ f y) (hBF : ∀ y,‖f y‖≤B) (hMF : ∀ y,‖deriv f y‖≤M)
    (hLip : ∀ y z : ℝ,‖deriv f y-deriv f z‖≤L*‖y-z‖)
    (hGm : Measurable (discountedGenerator X q f))
    (U : ℝ≥0 → Ω → ℝ) (hU : U = KLP2012.riskProcess X x l)
    (hUm : Measurable (Function.uncurry U))
    (u : ℕ → ℝ≥0) (n : ℕ) (h : ℝ≥0) (hh : 0 < h)
    (hu0 : u 0=0) (hu : ∀ i < n,u (i+1)=u i+h)
    (k : Ω → ℕ) (hkm : Measurable k)
    (hA : ∀ i < n,MeasurableSet[𝓕 (u i)] {ω | i < k ω})
    (hGi : ∀ i < n,IntegrableOn (fun ω=>discountedGenerator X q f (U (u i) ω)) {ω|i < k ω} P)
    (hHJB : ∀ i < n,∀ ω, i < k ω → ∀ r∈Icc (0:ℝ) δ,
      discountedGenerator X q f (U (u i) ω)+r*(1-deriv f (U (u i) ω)) ≤ 0)
    (hSmall : ∀ i < n,∀ ω,i < k ω →
      |Real.exp (-q*(h:ℝ))*(∫ ξ,f (U (u i) ω+X.X h ξ) ∂P) -
      f (U (u i) ω) - (h:ℝ)*discountedGenerator X q f (U (u i) ω)| ≤ (h:ℝ)*ε) :
    let D := KLP2012.cumulative l
    let E (t : ℝ≥0) := Real.exp (-q*(t:ℝ))
    (∫ ω,∑ i ∈ Finset.range n,(if i < k ω then E (u (i+1))*(D (u (i+1)) ω-D (u i) ω) else 0) ∂P) ≤
      f x+(n:ℝ)*((h:ℝ)*ε+δ*(h:ℝ)*(∫ ξ,min (2*M) (L*(‖X.X h ξ‖+δ*(h:ℝ))) ∂P))  := by sorry
