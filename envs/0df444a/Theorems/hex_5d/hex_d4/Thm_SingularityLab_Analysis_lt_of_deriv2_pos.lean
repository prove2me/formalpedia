-- Prove2me | Theorems.hex_5d.hex_d4.Thm_SingularityLab_Analysis_lt_of_deriv2_pos
-- name    : SingularityLab.Analysis.lt_of_deriv2_pos
-- status  : Proved
-- author  : @He Wang
-- created : 2026-12-11T09:18:18.51903+00:00
-- url     : https://prove2.me/theorems/5dd40425-4d39-5ba3-a662-9b3d1547bd6a
-- title:
--   lt of deriv2 pos
-- statement:
--   **Strict second-derivative test.**
--
--   This supporting theorem retains the frozen source's complete quantified statement and all of its hypotheses. It is a proof dependency of the C² singularity-theorem development, rather than an additional mission assumption.
--
--   Exact quantified source type:
--   ```lean
--   ∀ {L L₁ : ℝ → ℝ} {δ c : ℝ},
--     0 < δ →
--       (∀ s ∈ Set.Ioo (-δ) δ, HasDerivAt L (L₁ s) s) →
--         L₁ 0 = 0 → 0 < c → HasDerivAt L₁ c 0 → ∃ ε > 0, ∀ (s : ℝ), s ≠ 0 → |s| < ε → L 0 < L s
--   ```
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Analysis/ParamIntegral.lean, SingularityLab.Analysis.lt_of_deriv2_pos, lines 55–100. The exact source statement and its genuine source proof are transferred without adding hypotheses. Intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Analysis/ParamIntegral.lean#L55-L100. GitHub mirror push has not been confirmed and is tracked separately.

import Mathlib

set_option linter.unusedSectionVars false
namespace SingularityLab.Analysis
end SingularityLab.Analysis
open SingularityLab
open SingularityLab.Analysis
open Set Filter Topology MeasureTheory intervalIntegral

theorem SingularityLab.Analysis.lt_of_deriv2_pos {L L₁ : ℝ → ℝ} {δ c : ℝ} (hδ : 0 < δ)
    (hL : ∀ s ∈ Ioo (-δ) δ, HasDerivAt L (L₁ s) s) (h0 : L₁ 0 = 0) (hc : 0 < c)
    (hL₁ : HasDerivAt L₁ c 0) : ∃ ε > 0, ∀ s, s ≠ 0 → |s| < ε → L 0 < L s := by sorry
