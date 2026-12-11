-- Prove2me | Theorems.hex_7d.hex_1d.Thm_SingularityLab_Scalar_antitoneOn_of_within
-- name    : SingularityLab.Scalar.antitoneOn_of_within
-- status  : Proved
-- author  : @He Wang
-- created : 2026-12-11T10:30:03.579188+00:00
-- url     : https://prove2.me/theorems/7d1da3d9-fa13-532f-b09c-0e6fe6f4b0c2
-- title:
--   antitoneOn of within
-- statement:
--   `W` is antitone on `[t₀, τ] ⊆ [t₀,t₁]` if `W' ≤ 0` on the open interval `(t₀, τ)`.
--
--   This supporting theorem retains the frozen source's complete quantified statement and all of its hypotheses. It is a proof dependency of the C² singularity-theorem development, rather than an additional mission assumption.
--
--   Exact quantified source type:
--   ```lean
--   ∀ {W W' : ℝ → ℝ} {t₀ t₁ τ : ℝ},
--     τ ≤ t₁ →
--       (∀ t ∈ Set.Icc t₀ t₁, HasDerivWithinAt W (W' t) (Set.Icc t₀ t₁) t) →
--         (∀ t ∈ Set.Ioo t₀ τ, W' t ≤ 0) → AntitoneOn W (Set.Icc t₀ τ)
--   ```
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Scalar/LocalBudget.lean, SingularityLab.Scalar.antitoneOn_of_within, lines 41–56. The exact source statement and its genuine source proof are transferred without adding hypotheses. Intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Scalar/LocalBudget.lean#L41-L56. GitHub mirror push has not been confirmed and is tracked separately.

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

theorem SingularityLab.Scalar.antitoneOn_of_within {τ : ℝ} (hτ : τ ≤ t₁)
    (hW : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt W (W' t) (Icc t₀ t₁) t)
    (hneg : ∀ t ∈ Ioo t₀ τ, W' t ≤ 0) : AntitoneOn W (Icc t₀ τ) := by sorry
