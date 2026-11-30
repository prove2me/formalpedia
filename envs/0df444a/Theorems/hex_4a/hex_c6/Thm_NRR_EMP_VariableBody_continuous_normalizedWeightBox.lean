-- Prove2me | Theorems.hex_4a.hex_c6.Thm_NRR_EMP_VariableBody_continuous_normalizedWeightBox
-- name    : NRR.EMP.VariableBody.continuous_normalizedWeightBox
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:41:33.086008+00:00
-- url     : https://prove2.me/theorems/4ac6884f-2d00-5d2c-82b6-597de63136db
-- title:
--   Variable Body: continuous normalized Weight Box
-- statement:
--   **Continuity of the boxed selected weight.** The domain `BodySpace K A × X` is compact
--   Hausdorff, the weight box is compact Hausdorff, and the graph is closed, so the compact closed-graph
--   criterion gives continuity.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/NormalizedWeightContinuity.lean#L88-L93
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/NormalizedWeightContinuity.lean#L88-L93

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

theorem NRR.EMP.VariableBody.continuous_normalizedWeightBox
    (sites : SiteFamily X n) (hA : 0 < A) (hn : 0 < n) :
    Continuous (normalizedWeightBox (K := K) sites hA hn) := by sorry
