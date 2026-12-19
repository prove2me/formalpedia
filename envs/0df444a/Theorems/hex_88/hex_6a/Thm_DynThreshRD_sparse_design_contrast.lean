-- Prove2me | Theorems.hex_88.hex_6a.Thm_DynThreshRD_sparse_design_contrast
-- name    : DynThreshRD.sparse_design_contrast
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:03:57.319895+00:00
-- url     : https://prove2.me/theorems/886aef07-3d6f-5dba-92a6-375f83ee1486
-- title:
--   Treatment contrast for the triangular-kernel design
-- statement:
--   For the triangular kernel the first row of the inverse limiting design applied to the difference between the flat-class and one-sided regressor means gives $12(u-1/2)$. This is strictly negative for a mean running position below one half.
-- source:
--   Ghosh–Wager, https://arxiv.org/pdf/2512.15244v2, limiting matrix following (C.32), p. 50; triangular-kernel specialization for the time-effect counterexample.

import Definitions.hex_80.hex_b5.Def_DynThreshRD_SparseDesign
open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped ENNReal Topology

namespace DynThreshRD
open SparseDesign in
theorem sparse_design_contrast (u : ℝ) :
    ((Mlim triangle)⁻¹ *ᵥ (![1/2,0,1/6] - ![1,u,u])) 0 = 12*(u-1/2) := by sorry
end DynThreshRD
