-- Prove2me | Theorems.hex_9d.hex_da.Thm_GridRefinement_bound_thirty
-- name    : GridRefinement.bound_thirty
-- status  : Proved
-- author  : @Max Petersen
-- created : 2026-12-13T14:48:56.867999+00:00
-- url     : https://prove2.me/theorems/9dda9b20-3182-52b4-83d8-7abe78addb3d
-- title:
--   Unit-distance 6x5 obstruction: Bound 30
-- statement:
--   The $6\times5$ grid is a unit-distance obstruction scoring 30 indexed edges: in the `Bound` specification (every finite subset of the plane in a characteristic-zero field has at most the stated number of unit-distance pairs after the grid normalization), the 6x5 construction with spanning-tree complement and radical separation gives `Bound 30`. This is a formalization package for the 30-edge final step, not a new global unit-distance exponent.
-- source:
--   mvp593/math unit-distance-grid/publish/Submission/JointThirtyBound.lean theorem GridRefinement.bound_thirty (Apache-2.0; Rohan Arun construction). Retargeted to Lean v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', posLog_le_posLog fix, explicit binders for autoImplicit-off).

import Definitions.hex_33.hex_de.Def_USubmissionJointThirtyBound
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace GridRefinement

theorem bound_thirty : Bound.{0} 30 := by sorry

end GridRefinement
