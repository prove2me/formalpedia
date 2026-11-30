-- Prove2me | Theorems.hex_67.hex_5e.Thm_NRR_EMP_VariableBody_cellSet_eq_offDiag_halfspaces
-- name    : NRR.EMP.VariableBody.cellSet_eq_offDiag_halfspaces
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:30:01.607418+00:00
-- url     : https://prove2.me/theorems/675e3ff9-d27d-527c-a870-04428e975158
-- title:
--   Variable Body: cell Set eq off Diag halfspaces
-- statement:
--   **Off-diagonal halfspace representation.** The diagonal term `j = i` is the whole plane, so it
--   can be dropped, leaving the intersection over `j ≠ i`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/HalfspaceCoefficients.lean#L91-L100
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/HalfspaceCoefficients.lean#L91-L100

import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
import Definitions.hex_72.hex_d0.Def_NRR_PowerDiagram_CellAreaContinuityWeights
import Definitions.hex_18.hex_53.Def_NRR_ConfigurationSpace
import Definitions.hex_53.hex_22.Def_NRR_EMP_VariableBody_HalfspaceCoefficients
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open scoped RealInnerProductSpace
open NRR NRR.EMP NRR.EMP.VariableBody
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ} (hA : 0 < A)

theorem NRR.EMP.VariableBody.cellSet_eq_offDiag_halfspaces
    (C : BodySpace K A) (s : Config n)
    (w : Fin n → ℝ) (i : Fin n) :
    cellSet hA C s w i =
      (C.body : Set Plane) ∩
        ⋂ j : {j : Fin n // j ≠ i},
          Geometry.lowerClosedHalfspace
            (sepNormal s i j.1) (sepOffset s w i j.1) := by sorry
