-- Prove2me | Theorems.hex_61.hex_cf.Thm_NRR_PowerDiagram_bodyCellSet_addConstWeight
-- name    : NRR.PowerDiagram.bodyCellSet_addConstWeight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:19:49.917031+00:00
-- url     : https://prove2.me/theorems/61cf095b-c290-5c22-9058-bf8b5c4d9963
-- title:
--   Power Diagram: body Cell Set add Const Weight
-- statement:
--   **Restricted‑cell invariance under a constant weight shift.** Immediate from
--   `cell_addConstWeight`, since the restricted cell is `K ∩ cell`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/WeightShift.lean#L69-L72
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/WeightShift.lean#L69-L72

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_6d.hex_47.Def_NRR_PowerDiagram
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_ea.hex_ea.Def_NRR_EMP_WeightShift
set_option autoImplicit true
open NRR NRR.Geometry NRR.PowerDiagram
open NRR
variable {n : ℕ}
open NRR.PowerDiagram

theorem NRR.PowerDiagram.bodyCellSet_addConstWeight
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ) (c : ℝ) (i : Fin n) :
    bodyCellSet K s (EMP.addConstWeight w c) i = bodyCellSet K s w i := by sorry
