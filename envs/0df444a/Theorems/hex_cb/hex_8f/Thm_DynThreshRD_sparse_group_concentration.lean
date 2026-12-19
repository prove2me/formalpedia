-- Prove2me | Theorems.hex_cb.hex_8f.Thm_DynThreshRD_sparse_group_concentration
-- name    : DynThreshRD.sparse_group_concentration
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:28:11.378246+00:00
-- url     : https://prove2.me/theorems/cb8f9fc0-8d3e-50c3-af8c-d122609454fc
-- title:
--   Concentration of the normalized group weights and regressor moments
-- statement:
--   Along the active sample sizes, the empirical group weight and each weighted regression coordinate converge in probability to their fixed standardized-window moments.
-- source:
--   Ghosh–Wager, https://arxiv.org/pdf/2512.15244v2, empirical moments in (C.1) and their concentration, specialized to the one-visit counterexample.

import Theorems.hex_98.hex_49.Thm_DynThreshRD_sparse_group_moments
open scoped ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped ENNReal Topology

namespace DynThreshRD
open SparseDesign in
theorem sparse_group_concentration (b : Bool) (i : Option (Fin 3)) :
    ConvInProb (fun k => sampleLaw model 0 (size k)) (fun k D => empiricalMoment D (epoch k) b i) (groupMoment b i) := by sorry
end DynThreshRD
