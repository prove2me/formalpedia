-- Prove2me | Theorems.hex_87.hex_88.Thm_DynThreshRD_sparse_negative_contrast
-- name    : DynThreshRD.sparse_negative_contrast
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:28:42.865268+00:00
-- url     : https://prove2.me/theorems/87888bcd-64c1-56d1-88fe-d3e9d385ddeb
-- title:
--   The limiting centered score has a strictly negative treatment contrast
-- statement:
--   Both localized groups have positive weight. Applying the inverse triangular-kernel design to the centered high-outcome group score yields a strictly negative treatment coordinate.
-- source:
--   Sparse one-visit counterexample to Ghosh–Wager, https://arxiv.org/pdf/2512.15244v2, equations (C.1), (C.32).

import Definitions.hex_e8.hex_a9.Def_DynThreshRD_SparseStatistics
open scoped ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped ENNReal Topology

namespace DynThreshRD
open SparseDesign in
theorem sparse_negative_contrast :
    0 < groupMoment false none ∧ 0 < groupMoment true none ∧
    ((Mlim triangle)⁻¹ *ᵥ (fun i => groupMoment false (some i) -
      groupMoment false none * (groupMoment false (some i) + groupMoment true (some i)) /
        (groupMoment false none + groupMoment true none))) 0 < 0 := by sorry
end DynThreshRD
