-- Prove2me | Theorems.hex_d5.hex_a4.Thm_NRR_EMP_VariableBody_sepNormal_ne_zero
-- name    : NRR.EMP.VariableBody.sepNormal_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:30:46.129997+00:00
-- url     : https://prove2.me/theorems/d5a4d6a8-07cd-519a-8d68-4921907cb758
-- title:
--   Variable Body: sep Normal ne zero
-- statement:
--   Off-diagonal separating normals are nonzero, from injectivity of the sites.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/HalfspaceCoefficients.lean#L71-L74
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/HalfspaceCoefficients.lean#L71-L74

import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
import Definitions.hex_72.hex_d0.Def_NRR_PowerDiagram_CellAreaContinuityWeights
import Definitions.hex_18.hex_53.Def_NRR_ConfigurationSpace
import Definitions.hex_53.hex_22.Def_NRR_EMP_VariableBody_HalfspaceCoefficients
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open scoped RealInnerProductSpace
open NRR NRR.EMP NRR.EMP.VariableBody
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ} (hA : 0 < A)

theorem NRR.EMP.VariableBody.sepNormal_ne_zero
    (s : Config n) {i j : Fin n} (hij : i ≠ j) :
    sepNormal s i j ≠ 0 := by sorry
