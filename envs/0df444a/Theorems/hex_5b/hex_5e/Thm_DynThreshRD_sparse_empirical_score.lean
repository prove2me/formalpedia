-- Prove2me | Theorems.hex_5b.hex_5e.Thm_DynThreshRD_sparse_empirical_score
-- name    : DynThreshRD.sparse_empirical_score
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:31:23.652408+00:00
-- url     : https://prove2.me/theorems/5b5e2b53-a251-5aff-9d48-3e15df484082
-- title:
--   Exact subsequence score after removing the time fixed effects
-- statement:
--   At each active sample size, the empirical outcome score divided by squared bandwidth equals the high-outcome group regressor moment minus its weight times the pooled regressor mean in the active period, almost surely.
-- source:
--   Ghosh–Wager, https://arxiv.org/pdf/2512.15244v2, (C.1) and period centering in (C.32), specialized to the sparse design.

import Theorems.hex_71.hex_20.Thm_DynThreshRD_sparse_local_response
open scoped ENNReal Topology
open Classical
open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped ENNReal Topology

namespace DynThreshRD
open SparseDesign in
theorem sparse_empirical_score (k : ℕ) :
    ∀ᵐ D ∂sampleLaw model 0 (size k), ∀ i : Fin 3,
    (width (epoch k)^2)⁻¹ * vemp (1/2) 0 triangle (width (epoch k)) (size k) .Y D i =
      empiricalMoment D (epoch k) false (some i) -
        empiricalMoment D (epoch k) false none *
        (empiricalMoment D (epoch k) false (some i) + empiricalMoment D (epoch k) true (some i)) /
        (empiricalMoment D (epoch k) false none + empiricalMoment D (epoch k) true none) := by sorry
end DynThreshRD
