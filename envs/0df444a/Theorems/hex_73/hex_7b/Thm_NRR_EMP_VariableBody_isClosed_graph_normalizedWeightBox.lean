-- Prove2me | Theorems.hex_73.hex_7b.Thm_NRR_EMP_VariableBody_isClosed_graph_normalizedWeightBox
-- name    : NRR.EMP.VariableBody.isClosed_graph_normalizedWeightBox
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:41:41.356284+00:00
-- url     : https://prove2.me/theorems/737bdda8-84fb-55e3-864f-4e49a1866958
-- title:
--   Variable Body: is Closed graph normalized Weight Box
-- statement:
--   **The graph of the boxed selected weight is closed.** The pullback of the closed normalized
--   equal-area relation along the continuous coordinate inclusion `WeightBox → (Fin n → ℝ)` is a closed
--   relation that contains the graph (`normalizedWeight_isEqualArea`, `normalizedWeight_normalized`) and
--   selects uniquely (`normalizedWeight_unique`); apply the uniqueness closed-graph criterion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/NormalizedWeightContinuity.lean#L60-L83
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/NormalizedWeightContinuity.lean#L60-L83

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

theorem NRR.EMP.VariableBody.isClosed_graph_normalizedWeightBox
    (sites : SiteFamily X n) (hA : 0 < A) (hn : 0 < n) :
    IsClosed {
      z : (BodySpace K A × X) × WeightBox n (weightBound K sites) |
        z.2 = normalizedWeightBox sites hA hn z.1
    } := by sorry
