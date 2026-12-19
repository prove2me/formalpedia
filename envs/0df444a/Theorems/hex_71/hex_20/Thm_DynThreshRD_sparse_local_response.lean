-- Prove2me | Theorems.hex_71.hex_20.Thm_DynThreshRD_sparse_local_response
-- name    : DynThreshRD.sparse_local_response
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:29:10.447747+00:00
-- url     : https://prove2.me/theorems/71200edf-682e-5e60-b220-0d270cf76c60
-- title:
--   The outcome on positive regression weights at the active sample sizes
-- statement:
--   At the current active epoch, positive weights belong to the two visit groups. Their outcomes equal the inverse width and zero, respectively. At every other observed time the finite-horizon response is constant across all units with positive weight.
-- source:
--   Counterexample calculation for Ghosh–Wager, https://arxiv.org/pdf/2512.15244v2, (10), (11) and (C.32).

import Definitions.hex_e8.hex_a9.Def_DynThreshRD_SparseStatistics
import Theorems.hex_39.hex_e5.Thm_DynThreshRD_sparse_rates
import Theorems.hex_b3.hex_4a.Thm_DynThreshRD_sparse_sample_support
open scoped ENNReal Topology
open Classical
open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped ENNReal Topology

namespace DynThreshRD
open SparseDesign in
theorem sparse_local_response (k : ℕ) : ∀ᵐ D ∂sampleLaw model 0 (size k), ∀ (l : Fin (size k)) (p : ℕ),
    p ≤ size k → Kh triangle (width (epoch k)) 0 (Zt (D l) p) ≠ 0 →
    (if p = epoch k then
        (⌊Yt (D l) 0⌋₊ = groupLabel p false ∨ ⌊Yt (D l) 0⌋₊ = groupLabel p true) ∧
        Gam (1/2) (size k) .Y (D l) p =
          (if ⌊Yt (D l) 0⌋₊ = groupLabel p false then (width p)⁻¹ else 0)
      else Gam (1/2) (size k) .Y (D l) p = (if active p then (width p)⁻¹ else 0)) := by sorry
end DynThreshRD
