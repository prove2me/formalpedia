-- Prove2me | Theorems.hex_b2.hex_bb.Thm_NRR_EMP_VariableBody_areaVec_normalizedWeight_eq_target
-- name    : NRR.EMP.VariableBody.areaVec_normalizedWeight_eq_target
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:41:39.952548+00:00
-- url     : https://prove2.me/theorems/b2bbaad1-7121-5435-b68c-9e61cac8041e
-- title:
--   Variable Body: area Vec normalized Weight eq target
-- statement:
--   **The selected area vector is the constant target vector.** The equal-area property of the
--   selected weight says every cell of the partition realizes the average area `targetArea z.1 n`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/NormalizedWeightContinuity.lean#L116-L125
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/NormalizedWeightContinuity.lean#L116-L125

import Mathlib
import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
import Definitions.hex_fb.hex_f3.Def_NRR_EMP_VariableBody_AreaVector
import Definitions.hex_cd.hex_c9.Def_NRR_EMP_VariableBody_EqualAreaRelation
import Definitions.hex_15.hex_8a.Def_NRR_EMP_VariableBody_WeightBounds
import Definitions.hex_1a.hex_69.Def_NRR_EMP_VariableBody_WeightBox
import Definitions.hex_24.hex_85.Def_NRR_EMP_VariableBody_ClosedGraph
import Definitions.hex_d2.hex_9e.Def_NRR_EMP_VariableBody_NormalizedWeightContinuity
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
omit [CompactSpace X]

theorem NRR.EMP.VariableBody.areaVec_normalizedWeight_eq_target
    (sites : SiteFamily X n) (hA : 0 < A) (hn : 0 < n)
    (z : BodySpace K A × X) :
    areaVec hA z.1 (sites z.2)
      (normalizedWeight hA hn z.1 (sites z.2)) =
        fun _ => targetArea z.1 n := by sorry
