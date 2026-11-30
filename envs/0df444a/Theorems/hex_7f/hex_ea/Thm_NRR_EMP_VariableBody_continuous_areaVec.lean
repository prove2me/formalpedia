-- Prove2me | Theorems.hex_7f.hex_ea.Thm_NRR_EMP_VariableBody_continuous_areaVec
-- name    : NRR.EMP.VariableBody.continuous_areaVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:32:30.312354+00:00
-- url     : https://prove2.me/theorems/7fea646b-03f3-55e0-8903-18bda7db8bac
-- title:
--   Variable Body: continuous area Vec
-- statement:
--   **Joint continuity of the area vector.** The finite vector of restricted cell areas depends
--   continuously on the parent subbody, the configuration, and the weight vector.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/AreaVector.lean#L47-L53
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/AreaVector.lean#L47-L53

import Mathlib
import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
import Definitions.hex_c8.hex_94.Def_NRR_EMP_VariableBody_CellAreaContinuity
import Definitions.hex_fb.hex_f3.Def_NRR_EMP_VariableBody_AreaVector
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR NRR.EMP NRR.EMP.VariableBody
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}

theorem NRR.EMP.VariableBody.continuous_areaVec
    (hA : 0 < A) :
    Continuous fun z :
        BodySpace K A × Config n × (Fin n → ℝ) =>
      areaVec hA z.1 z.2.1 z.2.2 := by sorry
