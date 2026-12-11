-- Prove2me | Theorems.hex_7b.hex_22.Thm_SingularityLab_Analysis_exists_local_setup
-- name    : SingularityLab.Analysis.exists_local_setup
-- status  : Proved
-- author  : @He Wang
-- created : 2026-12-11T09:18:03.604408+00:00
-- url     : https://prove2.me/theorems/7b221624-98bb-56e1-9c4b-b8af5328fd0c
-- title:
--   exists local setup
-- statement:
--   **Common local flow** of a `C¹` field: common ball `closedBall x₀ r` of initial points, common
--   interval `[t₀−T, t₀+T]`, values in `closedBall x₀ R ⊆ W`, `‖Df‖ ≤ C` there, Lipschitz dependence
--   on the initial point.
--
--   This supporting theorem retains the frozen source's complete quantified statement and all of its hypotheses. It is a proof dependency of the C² singularity-theorem development, rather than an additional mission assumption.
--
--   Exact quantified source type:
--   ```lean
--   ∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : F → F}
--     {W : Set F},
--     IsOpen W →
--       ContDiffOn ℝ 1 f W →
--         ∀ {x₀ : F},
--           x₀ ∈ W →
--             ∀ (t₀ : ℝ),
--               ∃ R > 0,
--                 ∃ r > 0,
--                   ∃ T > 0,
--                     ∃ C ≥ 0,
--                       Metric.closedBall x₀ R ⊆ W ∧
--                         r < R ∧
--                           (∀ y ∈ Metric.closedBall x₀ R, ‖fderiv ℝ f y‖ ≤ C) ∧
--                             ∃ α,
--                               (∀ x ∈ Metric.closedBall x₀ r,
--                                   α x t₀ = x ∧
--                                     ∀ t ∈ Set.Icc (t₀ - T) (t₀ + T),
--                                       HasDerivWithinAt (α x) (f (α x t)) (Set.Icc (t₀ - T) (t₀ + T)) t ∧
--                                         α x t ∈ Metric.closedBall x₀ R) ∧
--                                 ∃ L',
--                                   ∀ t ∈ Set.Icc (t₀ - T) (t₀ + T),
--                                     LipschitzOnWith L' (fun x => α x t) (Metric.closedBall x₀ r)
--   ```
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Analysis/C1FlowLocal.lean, SingularityLab.Analysis.exists_local_setup, lines 73–128. The exact source statement and its genuine source proof are transferred without adding hypotheses. Intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Analysis/C1FlowLocal.lean#L73-L128. GitHub mirror push has not been confirmed and is tracked separately.

import Mathlib

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Analysis
end SingularityLab.Analysis
namespace SingularityLab.Analysis
end SingularityLab.Analysis
open SingularityLab
open SingularityLab.Analysis
open Set Metric Filter Topology Function intervalIntegral MeasureTheory
open scoped NNReal
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem SingularityLab.Analysis.exists_local_setup {f : F → F} {W : Set F} (hW : IsOpen W) (hf : ContDiffOn ℝ 1 f W)
    {x₀ : F} (hx₀ : x₀ ∈ W) (t₀ : ℝ) :
    ∃ R > (0 : ℝ), ∃ r > (0 : ℝ), ∃ T > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      closedBall x₀ R ⊆ W ∧ r < R ∧ (∀ y ∈ closedBall x₀ R, ‖fderiv ℝ f y‖ ≤ C) ∧
      ∃ α : F → ℝ → F, (∀ x ∈ closedBall x₀ r, α x t₀ = x ∧
        ∀ t ∈ Icc (t₀ - T) (t₀ + T),
          HasDerivWithinAt (α x) (f (α x t)) (Icc (t₀ - T) (t₀ + T)) t ∧
            α x t ∈ closedBall x₀ R) ∧
        ∃ L' : ℝ≥0, ∀ t ∈ Icc (t₀ - T) (t₀ + T), LipschitzOnWith L' (α · t) (closedBall x₀ r) := by sorry
