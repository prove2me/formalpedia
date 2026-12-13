-- Prove2me | Theorems.hex_63.hex_df.Thm_RefractedLevy2010_Bridges_levyMomentConvergenceFromExponents
-- name    : RefractedLevy2010.Bridges.levyMomentConvergenceFromExponents
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:31:25.878633+00:00
-- url     : https://prove2.me/theorems/63df36a1-bfc9-5fbb-9ffc-84dcd29624a6
-- title:
--   Lévy exponent convergence yields the exact moments of the coupled limit
-- statement:
--   Lévy exponent convergence yields the exact moments of the coupled limit.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter
open scoped NNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.levyMomentConvergenceFromExponents {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ℕ → ℝ≥0 → Ω → ℝ) (G : ℝ≥0 → Ω → ℝ)
    (hm : ∀ n t,Measurable (F n t)) (hg : ∀ t,Measurable (G t))
    (hU : ∀ᵐ ω ∂P,∀ T,TendstoUniformlyOn (fun n t => F n t ω) (fun t => G t ω) atTop (Iic T))
    (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ)
    (hf : ∀ θ,0≤θ → Tendsto (fun n => f n θ) atTop (𝓝 (g θ)))
    (hE : ∀ n t θ,0≤θ → Integrable (fun ω => Real.exp (θ*F n t ω)) P ∧
      (∫ ω,Real.exp (θ*F n t ω) ∂P)=Real.exp ((t:ℝ)*f n θ)) :
    ∀ t θ,0≤θ → Integrable (fun ω => Real.exp (θ*G t ω)) P ∧
      (∫ ω,Real.exp (θ*G t ω) ∂P)=Real.exp ((t:ℝ)*g θ)  := by sorry
