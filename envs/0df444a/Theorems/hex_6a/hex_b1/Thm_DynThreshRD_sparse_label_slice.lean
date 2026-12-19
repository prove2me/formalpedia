-- Prove2me | Theorems.hex_6a.hex_b1.Thm_DynThreshRD_sparse_label_slice
-- name    : DynThreshRD.sparse_label_slice
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:19:28.894749+00:00
-- url     : https://prove2.me/theorems/6ab1b083-6e8f-5f2a-bdbe-62bd08efa472
-- title:
--   Law on one geometric label in the sparse model
-- statement:
--   Restricting the trajectory law to label j gives the pushforward of its scheduled visit mark multiplied by the geometric mass of that label.
-- source:
--   Ghosh–Wager, https://arxiv.org/pdf/2512.15244v2, empirical averages in (11) and (C.1), specialized to the one-visit model.

import Theorems.hex_b2.hex_eb.Thm_DynThreshRD_sparse_path_laws
open scoped ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped ENNReal Topology

namespace DynThreshRD
open SparseDesign in
theorem sparse_label_slice (j : ℕ) : (law model 0).restrict {ω | ⌊Yt ω 0⌋₊ = j} =
    ENNReal.ofReal ((1/2:ℝ)^j * (1/2)) • (scheduled j).map (observations j) := by sorry
end DynThreshRD
