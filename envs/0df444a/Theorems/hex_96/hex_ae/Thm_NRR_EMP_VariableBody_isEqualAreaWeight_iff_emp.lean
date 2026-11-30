-- Prove2me | Theorems.hex_96.hex_ae.Thm_NRR_EMP_VariableBody_isEqualAreaWeight_iff_emp
-- name    : NRR.EMP.VariableBody.isEqualAreaWeight_iff_emp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:34:53.645577+00:00
-- url     : https://prove2.me/theorems/96ae8f73-0bf7-52ce-9b18-fcebe8f29f04
-- title:
--   Variable Body: is Equal Area Weight iff emp
-- statement:
--   The variable-body equal-area predicate is exactly the fixed-body predicate of `EMP` applied to
--   the solid body of `C`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/EqualAreaRelation.lean#L26-L29
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/EqualAreaRelation.lean#L26-L29

import Mathlib
import Definitions.hex_fb.hex_f3.Def_NRR_EMP_VariableBody_AreaVector
import Definitions.hex_cd.hex_c9.Def_NRR_EMP_VariableBody_EqualAreaRelation
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR NRR.EMP NRR.EMP.VariableBody
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}

theorem NRR.EMP.VariableBody.isEqualAreaWeight_iff_emp
    (hA : 0 < A) (C : BodySpace K A) (s : Config n) (w : Fin n → ℝ) :
    IsEqualAreaWeight hA C s w ↔ EMP.IsEqualAreaWeight (solidBody hA C) s.pts w := by sorry
