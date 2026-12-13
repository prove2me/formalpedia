-- Prove2me | Theorems.hex_7d.hex_8f.Thm_RefractedLevy2010_Bridges_compactIndependentLevySumLimit
-- name    : RefractedLevy2010.Bridges.compactIndependentLevySumLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:31:22.094271+00:00
-- url     : https://prove2.me/theorems/7d8ffc24-748e-5930-8ef0-713c774ddacc
-- title:
--   Independent compact-uniform approximations sum to a genuine spectrally negative Lévy path
-- statement:
--   Independent compact-uniform approximations sum to a genuine spectrally negative Lévy path.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.compactIndependentLevySumLimit {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (F : ℕ → ℝ≥0 → Ω → ℝ) (F₀ : ℝ≥0 → Ω → ℝ)
    (G : ℕ → ℝ≥0 → Ω' → ℝ) (G₀ : ℝ≥0 → Ω' → ℝ)
    (hF : ∀ n,IsLevyProcess (F n) P) (hG : ∀ n,IsLevyProcess (G n) Q)
    (hmF : ∀ n t,Measurable (F n t)) (hmG : ∀ n t,Measurable (G n t))
    (hmF₀ : ∀ t,Measurable (F₀ t)) (hmG₀ : ∀ t,Measurable (G₀ t))
    (hF₀ : F₀ 0=(fun _ => 0)) (hG₀ : G₀ 0=(fun _ => 0))
    (hUF : ∀ᵐ ω ∂P,∀ T,TendstoUniformlyOn (fun n t=>F n t ω) (fun t=>F₀ t ω) atTop (Iic T))
    (hUG : ∀ᵐ ω ∂Q,∀ T,TendstoUniformlyOn (fun n t=>G n t ω) (fun t=>G₀ t ω) atTop (Iic T))
    (a b : ℕ → ℝ)
    (hFa : ∀ᵐ ω ∂P,∀ n,Antitone (fun t => F n t ω-a n*(t:ℝ)))
    (hGa : ∀ᵐ ω ∂Q,∀ n,Antitone (fun t => G n t ω-b n*(t:ℝ))) :
    let Z (n : ℕ) (t : ℝ≥0) (ω : Ω × Ω') := F n t ω.1+G n t ω.2
    let Z₀ (t : ℝ≥0) (ω : Ω × Ω') := F₀ t ω.1+G₀ t ω.2
    (∀ n,IsLevyProcess (Z n) (P.prod Q)) ∧ IsLevyProcess Z₀ (P.prod Q) ∧
    (∀ n t,Measurable (Z n t)) ∧ (∀ t,Measurable (Z₀ t)) ∧
    (∀ᵐ ω ∂P.prod Q,∀ T,TendstoUniformlyOn (fun n t=>Z n t ω) (fun t=>Z₀ t ω) atTop (Iic T)) ∧
    (∀ᵐ ω ∂P.prod Q,∀ n t l,0<t → Tendsto (fun s => Z n s ω) (𝓝[<] t) (𝓝 l) → Z n t ω ≤ l) ∧
    (∀ᵐ ω ∂P.prod Q,∀ t l,0<t → Tendsto (fun s => Z₀ s ω) (𝓝[<] t) (𝓝 l) → Z₀ t ω ≤ l)  := by sorry
