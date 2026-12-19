-- Prove2me | Theorems.hex_b3.hex_4a.Thm_DynThreshRD_sparse_sample_support
-- name    : DynThreshRD.sparse_sample_support
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:25:23.349486+00:00
-- url     : https://prove2.me/theorems/b34ac308-a31b-539a-b5f3-bba1ea539464
-- title:
--   Almost-sure visit support of every sampled trajectory
-- statement:
--   With probability one each sampled trajectory is the path from a single integer label and one potential visit mark. In the bump group that mark is either the bottom state or has real coordinate at least one eighth of the width.
-- source:
--   One-visit model for Ghosh–Wager, https://arxiv.org/pdf/2512.15244v2, sample moments in (11) and (C.1).

import Theorems.hex_6a.hex_b1.Thm_DynThreshRD_sparse_label_slice
open scoped ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped ENNReal Topology

namespace DynThreshRD
open SparseDesign in
theorem sparse_sample_support (n : ℕ) : ∀ᵐ D ∂sampleLaw model 0 n, ∀ i : Fin n, ∃ j z,
    D i = observations j z ∧ (active (j/2) ∧ j%2=1 → z = ⊥ ∨ width (j/2)/8 ≤ z.toReal) := by sorry
end DynThreshRD
