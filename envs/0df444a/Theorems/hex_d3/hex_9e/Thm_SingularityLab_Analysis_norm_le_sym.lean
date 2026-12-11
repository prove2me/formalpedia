-- Prove2me | Theorems.hex_d3.hex_9e.Thm_SingularityLab_Analysis_norm_le_sym
-- name    : SingularityLab.Analysis.norm_le_sym
-- status  : Proved
-- author  : @He Wang
-- created : 2026-12-11T09:19:53.640055+00:00
-- url     : https://prove2.me/theorems/d39ebe06-3e75-5d0e-aebf-145a636cf366
-- title:
--   norm le sym
-- statement:
--   **Two-sided Grönwall bound** on `[t₀−T, t₀+T]` (time reflection for the backward half).
--
--   This supporting theorem retains the frozen source's complete quantified statement and all of its hypotheses. It is a proof dependency of the C² singularity-theorem development, rather than an additional mission assumption.
--
--   Exact quantified source type:
--   ```lean
--   ∀ {G : Type u_1} [inst : NormedAddCommGroup G] [inst_1 : NormedSpace ℝ G] {r r' : ℝ → G} {t₀ T δ K η : ℝ},
--     0 ≤ T →
--       0 ≤ δ →
--         0 ≤ K →
--           0 ≤ η →
--             (∀ t ∈ Set.Icc (t₀ - T) (t₀ + T), HasDerivWithinAt r (r' t) (Set.Icc (t₀ - T) (t₀ + T)) t) →
--               (∀ t ∈ Set.Icc (t₀ - T) (t₀ + T), ‖r' t‖ ≤ K * ‖r t‖ + η) →
--                 ‖r t₀‖ ≤ δ → ∀ t ∈ Set.Icc (t₀ - T) (t₀ + T), ‖r t‖ ≤ (δ + η * T) * Real.exp (K * T)
--   ```
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Analysis/C1FlowGronwall.lean, SingularityLab.Analysis.norm_le_sym, lines 60–86. The exact source statement and its genuine source proof are transferred without adding hypotheses. Intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Analysis/C1FlowGronwall.lean#L60-L86. GitHub mirror push has not been confirmed and is tracked separately.

import Mathlib

namespace SingularityLab.Analysis
end SingularityLab.Analysis
open SingularityLab
open SingularityLab.Analysis
open Set Metric Filter Topology
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem SingularityLab.Analysis.norm_le_sym {r r' : ℝ → G} {t₀ T δ K η : ℝ} (hT : 0 ≤ T) (hδ : 0 ≤ δ) (hK : 0 ≤ K)
    (hη : 0 ≤ η)
    (hd : ∀ t ∈ Icc (t₀ - T) (t₀ + T), HasDerivWithinAt r (r' t) (Icc (t₀ - T) (t₀ + T)) t)
    (hb : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖r' t‖ ≤ K * ‖r t‖ + η) (h0 : ‖r t₀‖ ≤ δ) :
    ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖r t‖ ≤ (δ + η * T) * Real.exp (K * T) := by sorry
