-- Prove2me | Theorems.hex_cc.hex_ae.Thm_NRR_EMP_VariableBody_continuous_normalizedWeight_compactFamily_apply
-- name    : NRR.EMP.VariableBody.continuous_normalizedWeight_compactFamily_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:41:41.460076+00:00
-- url     : https://prove2.me/theorems/ccaee71f-093c-50d2-8daf-7f6493185864
-- title:
--   Variable Body: continuous normalized Weight compact Family apply
-- statement:
--   **Coordinate continuity of the selected weight.** Each coordinate of the selected weight is
--   continuous, by composing the vector continuity with the coordinate projection.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/NormalizedWeightContinuity.lean#L106-L111
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/NormalizedWeightContinuity.lean#L106-L111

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

theorem NRR.EMP.VariableBody.continuous_normalizedWeight_compactFamily_apply
    (sites : SiteFamily X n) (hA : 0 < A) (hn : 0 < n)
    (i : Fin n) :
    Continuous fun z : BodySpace K A × X =>
      normalizedWeight hA hn z.1 (sites z.2) i := by sorry
