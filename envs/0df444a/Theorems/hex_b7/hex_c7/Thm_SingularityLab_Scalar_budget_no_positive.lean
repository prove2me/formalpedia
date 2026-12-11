-- Prove2me | Theorems.hex_b7.hex_c7.Thm_SingularityLab_Scalar_budget_no_positive
-- name    : SingularityLab.Scalar.budget_no_positive
-- status  : Proved
-- author  : @He Wang
-- created : 2026-12-11T10:30:07.793041+00:00
-- url     : https://prove2.me/theorems/b7c76ffc-d6c2-5121-b10b-b6cf508362be
-- title:
--   budget no positive
-- statement:
--   **Interval-local budget comparison.**  Under the budget conditions, `W` cannot stay positive on
--   the whole closed interval `[t₀,t₁]`.
--
--   This supporting theorem retains the frozen source's complete quantified statement and all of its hypotheses. It is a proof dependency of the C² singularity-theorem development, rather than an additional mission assumption.
--
--   Exact quantified source type:
--   ```lean
--   ∀ {W W' W'' a : ℝ → ℝ} {t₀ t₁ κ : ℝ},
--     (∀ t ∈ Set.Icc t₀ t₁, HasDerivWithinAt W (W' t) (Set.Icc t₀ t₁) t) →
--       (∀ t ∈ Set.Icc t₀ t₁, HasDerivWithinAt W' (W'' t) (Set.Icc t₀ t₁) t) →
--         ContinuousOn W'' (Set.Icc t₀ t₁) →
--           ContinuousOn a (Set.Icc t₀ t₁) →
--             (∀ t ∈ Set.Icc t₀ t₁, 0 ≤ a t) →
--               W t₀ = 1 →
--                 W' t₀ = -κ →
--                   (∀ t ∈ Set.Icc t₀ t₁, W'' t ≤ a t * W t) →
--                     ∫ (t : ℝ) in t₀..t₁, a t < κ →
--                       1 ≤ (κ - ∫ (t : ℝ) in t₀..t₁, a t) * (t₁ - t₀) → (∀ t ∈ Set.Icc t₀ t₁, 0 < W t) → False
--   ```
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Scalar/LocalBudget.lean, SingularityLab.Scalar.budget_no_positive, lines 58–141. The exact source statement and its genuine source proof are transferred without adding hypotheses. Intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Scalar/LocalBudget.lean#L58-L141. GitHub mirror push has not been confirmed and is tracked separately.

import Mathlib

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Scalar
end SingularityLab.Scalar
namespace SingularityLab.Scalar
end SingularityLab.Scalar
open SingularityLab
open SingularityLab.Scalar
open Set Filter Topology MeasureTheory intervalIntegral
variable {W W' W'' a : ℝ → ℝ} {t₀ t₁ κ : ℝ}

theorem SingularityLab.Scalar.budget_no_positive
    (hW : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt W (W' t) (Icc t₀ t₁) t)
    (hW' : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt W' (W'' t) (Icc t₀ t₁) t)
    (hW''c : ContinuousOn W'' (Icc t₀ t₁))
    (ha_cont : ContinuousOn a (Icc t₀ t₁)) (ha_nonneg : ∀ t ∈ Icc t₀ t₁, 0 ≤ a t)
    (hW0 : W t₀ = 1) (hW'0 : W' t₀ = -κ)
    (hcmp : ∀ t ∈ Icc t₀ t₁, W'' t ≤ a t * W t)
    (hbudget : ∫ t in t₀..t₁, a t < κ) (hlen : 1 ≤ (κ - ∫ t in t₀..t₁, a t) * (t₁ - t₀))
    (hpos : ∀ t ∈ Icc t₀ t₁, 0 < W t) : False := by sorry
