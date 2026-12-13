-- Prove2me | Theorems.hex_80.hex_c5.Thm_KLP2012_Bridges_originalRateMeshCell
-- name    : KLP2012.Bridges.originalRateMeshCell
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:49:48.416032+00:00
-- url     : https://prove2.me/theorems/80c55d6a-f659-5ba2-97a9-af3d5861f68c
-- title:
--   Independent Lévy increment and controlled remainder on one grid cell
-- statement:
--   Condition on the left grid history. Apply the uncontrolled semigroup estimate, then subtract the actual bounded cumulative payout and its controlled first-order remainder.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical KLP2012 Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.originalRateMeshCell {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x δ q ε : ℝ) (hδ : 0≤δ) (hq : 0≤q) (hε : 0≤ε)
    (l : ℝ≥0 → Ω → ℝ) (hl : AdmissibleRate X x δ l)
    (s t : ℝ≥0) (hst : s<t) (A : Set Ω) (hA : MeasurableSet[𝓕 s] A)
    (f : ℝ → ℝ) (hf : Differentiable ℝ f) (B M L : ℝ) (hL0 : 0≤L)
    (hBF : ∀ y,‖f y‖≤B) (hMF : ∀ y,‖deriv f y‖≤M)
    (hLip : ∀ y z : ℝ,‖deriv f y-deriv f z‖≤L*‖y-z‖)
    (hGm : Measurable (discountedGenerator X q f))
    (hGi : IntegrableOn (fun ω=>discountedGenerator X q f (KLP2012.riskProcess X x l s ω)) A P)
    (hHJB : ∀ ω∈A, ∀ r∈Icc (0:ℝ) δ,
      discountedGenerator X q f (KLP2012.riskProcess X x l s ω)+r*(1-deriv f (KLP2012.riskProcess X x l s ω))≤0)
    (hSmall : ∀ ω∈A,
      |Real.exp (-q*(↑(t-s):ℝ)) * (∫ ξ,f (KLP2012.riskProcess X x l s ω+X.X (t-s) ξ) ∂P) -
      f (KLP2012.riskProcess X x l s ω) -
      (↑(t-s):ℝ)*discountedGenerator X q f (KLP2012.riskProcess X x l s ω)| ≤ (↑(t-s):ℝ)*ε) :
    let U := KLP2012.riskProcess X x l
    let E (u : ℝ≥0) := Real.exp (-q*(u:ℝ))
    let D := KLP2012.cumulative l
    let h : ℝ := ↑(t-s)
    (∫ ω in A,E t*f (U t ω)-E s*f (U s ω)+E t*(D t ω-D s ω) ∂P)
      ≤ h*ε+δ*h*(∫ ξ,min (2*M) (L*(‖X.X (t-s) ξ‖+δ*h)) ∂P)  := by sorry
