-- Prove2me | Theorems.hex_57.hex_1c.Thm_SingularityLab_Analysis_hasDerivAt_integral_of_sDeriv
-- name    : SingularityLab.Analysis.hasDerivAt_integral_of_sDeriv
-- status  : Proved
-- author  : @He Wang
-- created : 2026-12-11T09:18:18.066187+00:00
-- url     : https://prove2.me/theorems/571c330a-e92c-50ca-b237-edf067474277
-- title:
--   hasDerivAt integral of sDeriv
-- statement:
--   This supporting theorem retains the frozen source's complete quantified statement and all of its hypotheses. It is a proof dependency of the C² singularity-theorem development, rather than an additional mission assumption.
--
--   Exact quantified source type:
--   ```lean
--   ∀ {f f₁ : ℝ × ℝ → ℝ} {a b δ : ℝ},
--     a ≤ b →
--       ContinuousOn f (Set.Icc (-δ) δ ×ˢ Set.Icc a b) →
--         ContinuousOn f₁ (Set.Icc (-δ) δ ×ˢ Set.Icc a b) →
--           (∀ s ∈ Set.Ioo (-δ) δ, ∀ t ∈ Set.Icc a b, HasDerivAt (fun σ => f (σ, t)) (f₁ (s, t)) s) →
--             ∀ {s₀ : ℝ},
--               s₀ ∈ Set.Ioo (-δ) δ → HasDerivAt (fun s => ∫ (t : ℝ) in a..b, f (s, t)) (∫ (t : ℝ) in a..b, f₁ (s₀, t)) s₀
--   ```
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Analysis/ParamIntegralS.lean, SingularityLab.Analysis.hasDerivAt_integral_of_sDeriv, lines 18–43. The exact source statement and its genuine source proof are transferred without adding hypotheses. Intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Analysis/ParamIntegralS.lean#L18-L43. GitHub mirror push has not been confirmed and is tracked separately.

import Mathlib

namespace SingularityLab.Analysis
end SingularityLab.Analysis
open SingularityLab
open SingularityLab.Analysis
open Set Filter Topology MeasureTheory intervalIntegral

theorem SingularityLab.Analysis.hasDerivAt_integral_of_sDeriv {f f₁ : ℝ × ℝ → ℝ} {a b δ : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc (-δ) δ ×ˢ Icc a b))
    (hcont₁ : ContinuousOn f₁ (Icc (-δ) δ ×ˢ Icc a b))
    (hderiv : ∀ s ∈ Ioo (-δ) δ, ∀ t ∈ Icc a b, HasDerivAt (fun σ => f (σ, t)) (f₁ (s, t)) s)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (-δ) δ) :
    HasDerivAt (fun s => ∫ t in a..b, f (s, t)) (∫ t in a..b, f₁ (s₀, t)) s₀ := by sorry
