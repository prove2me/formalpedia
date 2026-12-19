-- Prove2me | Theorems.hex_6f.hex_e0.Thm_DynThreshRD_sparse_label_envelope
-- name    : DynThreshRD.sparse_label_envelope
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:00:52.527745+00:00
-- url     : https://prove2.me/theorems/6fe08e9b-7db2-58f2-9879-bfc1a4e2876a
-- title:
--   Expectation of the sparse-history envelope
-- statement:
--   Under the sparse trajectory law, the first outcome recovers the geometric label. The expected envelope at each period is exactly two. The envelope equals one plus four to the period number on labels at least twice that number. It dominates the rare large discounted returns and density curvatures in the counterexample.
-- source:
--   Single-visit counterexample to Ghosh–Wager, https://arxiv.org/pdf/2512.15244v2, Assumptions 5–6 and Lemma C.5.

import Theorems.hex_b2.hex_eb.Thm_DynThreshRD_sparse_path_laws
open scoped ENNReal Topology
open scoped ENNReal Topology

namespace DynThreshRD
open SparseDesign in
theorem sparse_label_envelope (t : ℕ) :
    (law model 0).map (fun ω => ⌊Yt ω 0⌋₊) = geom ∧
    (∫⁻ ω, ENNReal.ofReal (1 + (if 2*t ≤ ⌊Yt ω 0⌋₊ then (4:ℝ)^t else 0)) ∂law model 0) = 2 := by sorry
end DynThreshRD
