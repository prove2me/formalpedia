-- Prove2me | Theorems.hex_d1.hex_bf.Thm_QEC_Bounds_BPTCommutingProjectorModel_squarePartitionA_regionErasureRecoverable_of_allSquareBlocks_or_empty
-- name    : QEC.Bounds.BPTCommutingProjectorModel.squarePartitionA_regionErasureRecoverable_of_allSquareBlocks_or_empty
-- status  : Open
-- author  : @marwahaha
-- created : 2026-11-19T08:25:45.601029+00:00
-- url     : https://prove2.me/theorems/d1bf23c3-0550-45bf-b0e0-59840a897274
-- title:
--   BPTCommuting Projector Model: square Partition A region Erasure Recoverable of all Square Blocks or empty
-- statement:
--   An empty color class is harmless: otherwise the proved #403 envelope assembly
--   applies.  This removes the former caller-supplied nonempty-A hypothesis.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Bounds/GeometricLocalityTradeoff/SquarePartition.lean#L2853-L2870
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Bounds/GeometricLocalityTradeoff/SquarePartition.lean#L2853-L2870

import Definitions.hex_3f.hex_82.Def_QEC_Bounds_GeometricLocalityTradeoff_BlockRecursion
import Definitions.hex_2f.hex_7f.Def_QEC_Bounds_BPTSeparatedUnion
import Definitions.hex_c1.hex_38.Def_QEC_Bounds_GeometricLocalityTradeoff_SquarePartition
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Bounds
open Classical
open Semantics
universe u v
open QEC.Bounds.BPTCommutingProjectorModel
variable {L : BPTQuditLattice} {kappa : Type v} [Fintype kappa]

theorem QEC.Bounds.BPTCommutingProjectorModel.squarePartitionA_regionErasureRecoverable_of_allSquareBlocks_or_empty
    (M : BPTCommutingProjectorModel L kappa) {blockWidth margin envelopeWidth : Nat}
    (hblockWidth : 0 < blockWidth) (hrangeBlock : M.interactionRange ≤ blockWidth)
    (hrangeMargin : M.interactionRange ≤ margin)
    (henvelope : blockWidth + margin + margin = envelopeWidth)
    (hall : M.AllSquareBlocksRecoverable envelopeWidth)
    (hempty : M.RegionErasureRecoverable (∅ : Finset L.Site)) :
    M.RegionErasureRecoverable (L.lattice.squarePartitionA blockWidth margin) := by sorry
