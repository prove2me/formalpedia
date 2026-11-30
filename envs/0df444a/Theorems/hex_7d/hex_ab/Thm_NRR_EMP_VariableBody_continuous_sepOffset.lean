-- Prove2me | Theorems.hex_7d.hex_ab.Thm_NRR_EMP_VariableBody_continuous_sepOffset
-- name    : NRR.EMP.VariableBody.continuous_sepOffset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:35:13.665899+00:00
-- url     : https://prove2.me/theorems/7dab3212-c182-4908-934c-0795d5ba5bba
-- title:
--   Variable Body: continuous sep Offset
-- statement:
--   The separating offset varies continuously with the configuration and the weights jointly.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/HalfspaceCoefficients.lean#L54-L68
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/HalfspaceCoefficients.lean#L54-L68

import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
import Definitions.hex_72.hex_d0.Def_NRR_PowerDiagram_CellAreaContinuityWeights
import Definitions.hex_18.hex_53.Def_NRR_ConfigurationSpace
import Definitions.hex_53.hex_22.Def_NRR_EMP_VariableBody_HalfspaceCoefficients
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open scoped RealInnerProductSpace
open NRR NRR.EMP NRR.EMP.VariableBody
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ} (hA : 0 < A)

theorem NRR.EMP.VariableBody.continuous_sepOffset (i j : Fin n) :
    Continuous fun z : Config n × (Fin n → ℝ) =>
      sepOffset z.1 z.2 i j := by sorry
