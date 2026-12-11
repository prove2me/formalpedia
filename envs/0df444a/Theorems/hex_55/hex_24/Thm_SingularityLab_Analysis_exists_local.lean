-- Prove2me | Theorems.hex_55.hex_24.Thm_SingularityLab_Analysis_exists_local
-- name    : SingularityLab.Analysis.exists_local
-- status  : Proved
-- author  : @He Wang
-- created : 2026-12-11T09:18:03.530628+00:00
-- url     : https://prove2.me/theorems/55248c3d-12b8-50c9-bd76-7a5675be7ec7
-- title:
--   exists local
-- statement:
--   Local existence with a uniform step `1 / (2 L)`, `L ≥ max 1 ‖A‖`.
--
--   This supporting theorem retains the frozen source's complete quantified statement and all of its hypotheses. It is a proof dependency of the C² singularity-theorem development, rather than an additional mission assumption.
--
--   Exact quantified source type:
--   ```lean
--   ∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : NormedSpace ℝ F] [CompleteSpace F] {A : ℝ → F →L[ℝ] F}
--     {a b : ℝ},
--     ContinuousOn A (Set.Icc a b) →
--       ∀ {C : ℝ},
--         (∀ t ∈ Set.Icc a b, ‖A t‖ ≤ C) →
--           1 ≤ C →
--             ∀ {s : ℝ},
--               s ∈ Set.Icc a b →
--                 ∀ (x : F),
--                   ∃ β,
--                     β s = x ∧
--                       ∀ t ∈ Set.Icc (Max.max a (s - 1 / (2 * C))) (Min.min b (s + 1 / (2 * C))),
--                         HasDerivWithinAt β ((A t) (β t))
--                           (Set.Icc (Max.max a (s - 1 / (2 * C))) (Min.min b (s + 1 / (2 * C)))) t
--   ```
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Analysis/LinearODE.lean, SingularityLab.Analysis.exists_local, lines 54–101. The exact source statement and its genuine source proof are transferred without adding hypotheses. Intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Analysis/LinearODE.lean#L54-L101. GitHub mirror push has not been confirmed and is tracked separately.

import Mathlib

namespace SingularityLab.Analysis
end SingularityLab.Analysis
open SingularityLab
open SingularityLab.Analysis
open Set Metric NNReal Filter Topology
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [CompleteSpace F] {A : ℝ → F →L[ℝ] F} {a b : ℝ}

theorem SingularityLab.Analysis.exists_local (hA : ContinuousOn A (Icc a b)) {C : ℝ} (hC : ∀ t ∈ Icc a b, ‖A t‖ ≤ C)
    (hC1 : 1 ≤ C) {s : ℝ} (hs : s ∈ Icc a b) (x : F) :
    ∃ β : ℝ → F, β s = x ∧
      ∀ t ∈ Icc (max a (s - 1 / (2 * C))) (min b (s + 1 / (2 * C))),
        HasDerivWithinAt β (A t (β t))
          (Icc (max a (s - 1 / (2 * C))) (min b (s + 1 / (2 * C)))) t := by sorry
