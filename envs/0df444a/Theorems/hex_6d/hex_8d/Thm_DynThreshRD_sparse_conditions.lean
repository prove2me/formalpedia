-- Prove2me | Theorems.hex_6d.hex_8d.Thm_DynThreshRD_sparse_conditions
-- name    : DynThreshRD.sparse_conditions
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:17:29.967657+00:00
-- url     : https://prove2.me/theorems/6d8d4b78-3cd2-5666-8280-fb05340c2596
-- title:
--   All repaired Theorem 5 hypotheses hold in the one-visit design
-- statement:
--   The geometric one-visit model at cutoff zero, infinite horizon and discount one half satisfies all hypotheses of the corrected Theorem 5 and Theorem 4 with the triangular kernel, bandwidth n to the power −1/5, and observed horizon n. The bandwidth at n=0 is one.
-- source:
--   Ghosh–Wager, https://arxiv.org/pdf/2512.15244v2, Theorems 4–5, pp. 9–10, including the two repaired hypotheses in the mission statement.

import Theorems.hex_50.hex_32.Thm_DynThreshRD_sparse_first_stage
import Theorems.hex_10.hex_bc.Thm_DynThreshRD_sparse_assumptions56
import Theorems.hex_87.hex_60.Thm_DynThreshRD_sparse_joint_derivatives
import Theorems.hex_39.hex_e5.Thm_DynThreshRD_sparse_rates
import Theorems.hex_47.hex_c4.Thm_DynThreshRD_sparse_moment_bounds
open scoped ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped ENNReal Topology

namespace DynThreshRD
open SparseDesign in
theorem sparse_conditions :
    Thm5Conditions_v2 model ⊤ (1/2) 0 density triangle bandwidth id ∧
    Thm4Conditions model ⊤ (1/2) 0 density triangle bandwidth id := by sorry
end DynThreshRD
