-- Prove2me | Theorems.hex_51.hex_3f.Thm_NRR_EMP_VariableBody_continuous_areaVec_normalizedWeight_compactFamily
-- name    : NRR.EMP.VariableBody.continuous_areaVec_normalizedWeight_compactFamily
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:41:43.323786+00:00
-- url     : https://prove2.me/theorems/513f94ac-f1d7-5acd-ba95-b51bed44a415
-- title:
--   Variable Body: continuous area Vec normalized Weight compact Family
-- statement:
--   **Continuity of the selected area vector.** By the constant-target identity, the selected area
--   vector equals the continuous map `z ↦ fun _ => targetArea z.1 n`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/NormalizedWeightContinuity.lean#L130-L142
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/NormalizedWeightContinuity.lean#L130-L142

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

theorem NRR.EMP.VariableBody.continuous_areaVec_normalizedWeight_compactFamily
    (sites : SiteFamily X n) (hA : 0 < A) (hn : 0 < n) :
    Continuous fun z : BodySpace K A × X =>
      areaVec hA z.1 (sites z.2)
        (normalizedWeight hA hn z.1 (sites z.2)) := by sorry
