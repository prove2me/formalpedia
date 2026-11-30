-- Prove2me | Theorems.hex_4e.hex_d4.Thm_NRR_EMP_VariableBody_isEqualAreaWeight_iff_areaVec
-- name    : NRR.EMP.VariableBody.isEqualAreaWeight_iff_areaVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:32:40.422874+00:00
-- url     : https://prove2.me/theorems/4ed4a841-0440-5f91-ae85-e9b5778c4da1
-- title:
--   Variable Body: is Equal Area Weight iff area Vec
-- statement:
--   The equal-area predicate as a componentwise equality of the area vector with the target area.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/EqualAreaRelation.lean#L32-L35
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/EqualAreaRelation.lean#L32-L35

import Mathlib
import Definitions.hex_fb.hex_f3.Def_NRR_EMP_VariableBody_AreaVector
import Definitions.hex_cd.hex_c9.Def_NRR_EMP_VariableBody_EqualAreaRelation
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR NRR.EMP NRR.EMP.VariableBody
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}

theorem NRR.EMP.VariableBody.isEqualAreaWeight_iff_areaVec
    (hA : 0 < A) (C : BodySpace K A) (s : Config n) (w : Fin n → ℝ) :
    IsEqualAreaWeight hA C s w ↔ ∀ i, areaVec hA C s w i = targetArea C n := by sorry
