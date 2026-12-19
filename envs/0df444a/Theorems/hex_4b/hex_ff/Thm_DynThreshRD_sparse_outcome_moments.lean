-- Prove2me | Theorems.hex_4b.hex_ff.Thm_DynThreshRD_sparse_outcome_moments
-- name    : DynThreshRD.sparse_outcome_moments
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:13:45.884267+00:00
-- url     : https://prove2.me/theorems/4bff6c85-cd3f-55e6-8252-738103632a6f
-- title:
--   Uniform second moment of observed outcomes in the one-visit model
-- statement:
--   A single finite constant bounds the raw outcome second moment at all periods, including the initial period that records the geometric label.
-- source:
--   Ghosh–Wager, https://arxiv.org/pdf/2512.15244v2, Assumption 5(iv), evaluated on the one-visit model.

import Theorems.hex_47.hex_c4.Thm_DynThreshRD_sparse_moment_bounds
open scoped ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped ENNReal Topology

namespace DynThreshRD
open SparseDesign in
theorem sparse_outcome_moments : ∃ C : ℝ, ∀ t : ℕ, (∫⁻ ω, ‖Yt ω t‖ₑ ^ 2 ∂law model 0) ≤ ENNReal.ofReal C := by sorry
end DynThreshRD
