-- Prove2me | Theorems.hex_91.hex_f4.Thm_NRR_ConvexPartition_iUnion_piece_eq
-- name    : NRR.ConvexPartition.iUnion_piece_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:18:00.560254+00:00
-- url     : https://prove2.me/theorems/91f42781-56f9-4706-939a-bb494b44e222
-- title:
--   Convex Partition: i Union piece eq
-- statement:
--   The pieces of a convex partition union (as sets) to the whole body `K`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Partition/ConvexPartition.lean#L62-L64
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Partition/ConvexPartition.lean#L62-L64

import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_27.hex_51.Def_NRR_Partition_ConvexPartition
set_option autoImplicit true
open MeasureTheory
open NRR
open NRR.ConvexPartition

theorem NRR.ConvexPartition.iUnion_piece_eq {K : Body} {n : ℕ} (P : ConvexPartition K n) :
    ⋃ i, (P.piece i : Set E2) = (K : Set E2) := by sorry
