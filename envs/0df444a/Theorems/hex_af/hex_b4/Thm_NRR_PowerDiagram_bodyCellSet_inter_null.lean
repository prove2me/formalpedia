-- Prove2me | Theorems.hex_af.hex_b4.Thm_NRR_PowerDiagram_bodyCellSet_inter_null
-- name    : NRR.PowerDiagram.bodyCellSet_inter_null
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:45:28.565933+00:00
-- url     : https://prove2.me/theorems/afb4ed9a-404f-5d8d-a9cf-6655e39df058
-- title:
--   Power Diagram: body Cell Set inter null
-- statement:
--   **Null overlap.** For an injective site family, the overlap of two distinct restricted power
--   cells is Lebesgue‑null: it embeds into the overlap of the full (nondegenerate) cells, which is
--   null by `cell_inter_null`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/BodyCellPartition.lean#L58-L62
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/BodyCellPartition.lean#L58-L62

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

theorem NRR.PowerDiagram.bodyCellSet_inter_null (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ)
    (hs : Function.Injective s) {i j : Fin n} (hij : i ≠ j) :
    volume (bodyCellSet K s w i ∩ bodyCellSet K s w j) = 0 := by sorry
