-- Prove2me | Theorems.hex_87.hex_60.Thm_DynThreshRD_sparse_joint_derivatives
-- name    : DynThreshRD.sparse_joint_derivatives
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:15:39.835866+00:00
-- url     : https://prove2.me/theorems/876043df-f82b-5b12-8d13-5f1f22e4a290
-- title:
--   Joint second-derivative envelope for the sparse model
-- statement:
--   The sparse one-visit design satisfies the repaired joint second-derivative assumption for both responses and both forced actions.
-- source:
--   Ghosh–Wager, https://arxiv.org/pdf/2512.15244v2, envelope invoked on p. 49 in Lemma C.5 and added in the second formalization.

import Theorems.hex_2d.hex_60.Thm_DynThreshRD_sparse_discounted_envelopes
import Theorems.hex_47.hex_c4.Thm_DynThreshRD_sparse_moment_bounds
import Theorems.hex_31.hex_df.Thm_DynThreshRD_sparse_density_curvature
open scoped ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped ENNReal Topology

namespace DynThreshRD
open SparseDesign in
theorem sparse_joint_derivatives : JointSecondDerivEnvelope model ⊤ (1/2) 0 density := by sorry
end DynThreshRD
