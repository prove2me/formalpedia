-- Prove2me | Theorems.hex_8e.hex_e4.Thm_NRR_EMP_VariableBody_canonicalCell_carrier
-- name    : NRR.EMP.VariableBody.canonicalCell_carrier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:43:34.899448+00:00
-- url     : https://prove2.me/theorems/8ee42917-10eb-5741-82a9-8910893da255
-- title:
--   Variable Body: canonical Cell carrier
-- statement:
--   The Variable Body construction uses the canonical Cell carrier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/CanonicalCell.lean#L56-L62
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/CanonicalCell.lean#L56-L62

import Definitions.hex_fb.hex_f3.Def_NRR_EMP_VariableBody_AreaVector
import Definitions.hex_d2.hex_9e.Def_NRR_EMP_VariableBody_NormalizedWeightContinuity
import Definitions.hex_b9.hex_b9.Def_NRR_EMP_VariableBody_CanonicalCell
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
omit [CompactSpace X]

theorem NRR.EMP.VariableBody.canonicalCell_carrier
    (sites : SiteFamily X n) (hA : 0 < A) (hn : 0 < n)
    (z : BodySpace K A × X) (i : Fin n) :
    ((canonicalCell sites hA hn z i).body : Set Plane) =
      cellSet hA z.1 (sites z.2)
        (normalizedWeight hA hn z.1 (sites z.2)) i := by sorry

attribute [defeq] NRR.EMP.VariableBody.canonicalCell_carrier
