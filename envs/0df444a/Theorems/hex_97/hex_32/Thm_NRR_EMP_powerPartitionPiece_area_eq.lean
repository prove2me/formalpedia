-- Prove2me | Theorems.hex_97.hex_32.Thm_NRR_EMP_powerPartitionPiece_area_eq
-- name    : NRR.EMP.powerPartitionPiece_area_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:30:53.563893+00:00
-- url     : https://prove2.me/theorems/97329425-00ac-5a8c-90b7-a1cb5d8d55ea
-- title:
--   EMP: power Partition Piece area eq
-- statement:
--   **Equal area.** Each equal‑area power‑cell piece has area exactly the average `K.area / n`,
--   because the normalized weight is an equal‑area weight
--   (`EMP.normalizedWeight_isEqualArea`).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/PowerPartitionPieces.lean#L69-L74
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/PowerPartitionPieces.lean#L69-L74

import Mathlib
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
import Definitions.hex_5b.hex_c0.Def_NRR_EMP_NormalizedWeightSelection
import Definitions.hex_a3.hex_59.Def_NRR_EMP_PowerCellPositiveArea
import Definitions.hex_3c.hex_b7.Def_NRR_EMP_PowerPartitionPieces
set_option autoImplicit true
open NRR NRR.Geometry MeasureTheory
open NRR
variable {n : ℕ}

theorem NRR.EMP.powerPartitionPiece_area_eq
    (K : Geometry.ConvexBody Plane) (s : Config n) (hn : 0 < n)
    (hK : 0 < K.area) (i : Fin n) :
    (EMP.powerPartitionPiece K s hn hK i).area = K.area / n := by sorry
