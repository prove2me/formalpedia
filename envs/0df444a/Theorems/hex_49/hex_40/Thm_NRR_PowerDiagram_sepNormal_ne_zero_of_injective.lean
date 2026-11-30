-- Prove2me | Theorems.hex_49.hex_40.Thm_NRR_PowerDiagram_sepNormal_ne_zero_of_injective
-- name    : NRR.PowerDiagram.sepNormal_ne_zero_of_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:51:29.309129+00:00
-- url     : https://prove2.me/theorems/4940bfb4-18d9-5b51-9d0b-aad2d9a7df92
-- title:
--   Power Diagram: sep Normal ne zero of injective
-- statement:
--   For an injective family of sites, distinct indices give a nonzero separating normal:
--   `sepNormal s i j = 2 • (sⱼ - sᵢ)` is nonzero because `sᵢ ≠ sⱼ`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/BodyCellPartition.lean#L50-L53
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/BodyCellPartition.lean#L50-L53

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_21.hex_fc.Def_NRR_PowerDiagram_Defs
import Definitions.hex_43.hex_07.Def_NRR_PowerDiagram_CellGeometry
import Definitions.hex_25.hex_95.Def_NRR_PowerDiagram_CellOverlap
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
import Definitions.hex_6c.hex_f1.Def_NRR_PowerDiagram_BodyCellPartition
set_option autoImplicit true
open NRR NRR.Geometry MeasureTheory
open NRR NRR.PowerDiagram
variable {n : ℕ}

theorem NRR.PowerDiagram.sepNormal_ne_zero_of_injective (s : Fin n → E2) (hs : Function.Injective s)
    {i j : Fin n} (hij : i ≠ j) :
    sepNormal s i j ≠ 0 := by sorry
