-- Prove2me | Theorems.hex_94.hex_7d.Thm_NRR_EMP_powerPartitionPiece_carrier
-- name    : NRR.EMP.powerPartitionPiece_carrier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:30:37.396033+00:00
-- url     : https://prove2.me/theorems/947d0c32-5e44-55fe-b18c-dfefd6e11b19
-- title:
--   EMP: power Partition Piece carrier
-- statement:
--   The carrier of the equal‑area power‑cell piece is the restricted cell set of the normalized
--   weight.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/PowerPartitionPieces.lean#L50-L55
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/PowerPartitionPieces.lean#L50-L55

import Mathlib
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
import Definitions.hex_5b.hex_c0.Def_NRR_EMP_NormalizedWeightSelection
import Definitions.hex_a3.hex_59.Def_NRR_EMP_PowerCellPositiveArea
import Definitions.hex_3c.hex_b7.Def_NRR_EMP_PowerPartitionPieces
set_option autoImplicit true
open NRR NRR.Geometry MeasureTheory
open NRR
variable {n : ℕ}

theorem NRR.EMP.powerPartitionPiece_carrier
    (K : Geometry.ConvexBody Plane) (s : Config n) (hn : 0 < n)
    (hK : 0 < K.area) (i : Fin n) :
    (EMP.powerPartitionPiece K s hn hK i : Set Plane) =
      PowerDiagram.bodyCellSet K s.pts
        (EMP.normalizedWeight K s.pts hn s.injective_pts) i := by sorry

attribute [defeq] NRR.EMP.powerPartitionPiece_carrier
