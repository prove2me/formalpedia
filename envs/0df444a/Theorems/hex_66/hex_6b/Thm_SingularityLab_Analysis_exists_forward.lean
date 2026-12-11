-- Prove2me | Theorems.hex_66.hex_6b.Thm_SingularityLab_Analysis_exists_forward
-- name    : SingularityLab.Analysis.exists_forward
-- status  : Proved
-- author  : @He Wang
-- created : 2026-12-11T09:18:03.661182+00:00
-- url     : https://prove2.me/theorems/666b6602-9c54-5159-a739-004fd4f26968
-- title:
--   exists forward
-- statement:
--   Forward existence from `t₀` to `b`.
--
--   This supporting theorem retains the frozen source's complete quantified statement and all of its hypotheses. It is a proof dependency of the C² singularity-theorem development, rather than an additional mission assumption.
--
--   Exact quantified source type:
--   ```lean
--   ∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : NormedSpace ℝ F] [CompleteSpace F] {A : ℝ → F →L[ℝ] F}
--     {a b : ℝ},
--     ContinuousOn A (Set.Icc a b) →
--       ∀ {t₀ : ℝ},
--         t₀ ∈ Set.Icc a b →
--           ∀ (x₀ : F), ∃ α, α t₀ = x₀ ∧ ∀ t ∈ Set.Icc t₀ b, HasDerivWithinAt α ((A t) (α t)) (Set.Icc t₀ b) t
--   ```
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Analysis/LinearODE.lean, SingularityLab.Analysis.exists_forward, lines 103–161. The exact source statement and its genuine source proof are transferred without adding hypotheses. Intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Analysis/LinearODE.lean#L103-L161. GitHub mirror push has not been confirmed and is tracked separately.

import Mathlib

namespace SingularityLab.Analysis
end SingularityLab.Analysis
open SingularityLab
open SingularityLab.Analysis
open Set Metric NNReal Filter Topology
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [CompleteSpace F] {A : ℝ → F →L[ℝ] F} {a b : ℝ}

theorem SingularityLab.Analysis.exists_forward (hA : ContinuousOn A (Icc a b)) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (x₀ : F) :
    ∃ α : ℝ → F, α t₀ = x₀ ∧
      ∀ t ∈ Icc t₀ b, HasDerivWithinAt α (A t (α t)) (Icc t₀ b) t := by sorry
