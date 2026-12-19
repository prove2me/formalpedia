-- Prove2me | Theorems.hex_50.hex_32.Thm_DynThreshRD_sparse_first_stage
-- name    : DynThreshRD.sparse_first_stage
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:15:05.007634+00:00
-- url     : https://prove2.me/theorems/503244b4-c1ce-5310-aad1-c6f4e5a1a365
-- title:
--   Positive running density and treatment first stage in the sparse model
-- statement:
--   At the zero cutoff the one-visit model satisfies Assumptions 3 and 4. The discounted density sum and the discounted treatment jump are positive in expectation.
-- source:
--   Ghosh–Wager, https://arxiv.org/pdf/2512.15244v2, Assumptions 3–4, p. 6, evaluated at the zero cutoff.

import Theorems.hex_ea.hex_4b.Thm_DynThreshRD_sparse_running_density
import Theorems.hex_47.hex_c4.Thm_DynThreshRD_sparse_moment_bounds
import Theorems.hex_31.hex_df.Thm_DynThreshRD_sparse_density_curvature
open scoped ENNReal Topology
open Classical
open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped ENNReal Topology

namespace DynThreshRD
open SparseDesign in
theorem sparse_first_stage : Assumption3 model ⊤ (1/2) 0 density ∧ Assumption4 model ⊤ (1/2) 0 density := by sorry
end DynThreshRD
