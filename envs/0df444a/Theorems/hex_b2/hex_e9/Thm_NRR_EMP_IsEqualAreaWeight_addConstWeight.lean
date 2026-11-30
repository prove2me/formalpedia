-- Prove2me | Theorems.hex_b2.hex_e9.Thm_NRR_EMP_IsEqualAreaWeight_addConstWeight
-- name    : NRR.EMP.IsEqualAreaWeight_addConstWeight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:41:42.97971+00:00
-- url     : https://prove2.me/theorems/b2e98ff8-9247-5167-8a48-46057cb9b189
-- title:
--   EMP: Is Equal Area Weight add Const Weight
-- statement:
--   **Equal‑area invariance under a constant weight shift.** Since the area vector is unchanged
--   (`areaVec_addConstWeight`), the equal‑area property is preserved.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/WeightShift.lean#L89-L97
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/WeightShift.lean#L89-L97

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_6d.hex_47.Def_NRR_PowerDiagram
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_ea.hex_ea.Def_NRR_EMP_WeightShift
set_option autoImplicit true
open NRR NRR.Geometry NRR.PowerDiagram
open NRR
variable {n : ℕ}
open NRR.EMP

theorem NRR.EMP.IsEqualAreaWeight_addConstWeight
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ) (c : ℝ)
    (hw : EMP.IsEqualAreaWeight K s w) :
    EMP.IsEqualAreaWeight K s (EMP.addConstWeight w c) := by sorry
