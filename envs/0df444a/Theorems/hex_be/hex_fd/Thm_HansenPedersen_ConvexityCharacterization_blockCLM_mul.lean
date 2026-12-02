-- Prove2me | Theorems.hex_be.hex_fd.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_mul
-- name    : HansenPedersen.ConvexityCharacterization.blockCLM_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:57:40.689956+00:00
-- url     : https://prove2.me/theorems/befdf616-e03a-5f7b-89fe-95a0496ba7e8
-- title:
--   Convexity Characterization: block CLM mul
-- statement:
--   Multiplication of concrete two-by-two block operators follows ordinary
--   matrix multiplication of the entries.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/CompressionInequality/BlockMatrix.lean#L94-L98
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/CompressionInequality/BlockMatrix.lean#L94-L98

import Definitions.hex_42.hex_c1.Def_Quantum_TraceInequality_Core
import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_13.hex_9d.Def_Quantum_TraceInequality_UnitaryBlockMatrix
import Definitions.hex_2a.hex_2b.Def_Quantum_TraceInequality_CompressionInequality_BlockMatrix
set_option autoImplicit true
open HansenPedersen
universe u
open CFC MeasureTheory
open scoped Topology
open Filter
open HansenPedersen.ConvexityCharacterization
variable {K : Type*}
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
omit [CompleteSpace K]

theorem HansenPedersen.ConvexityCharacterization.blockCLM_mul (a b c d e f g h : L K) :
    blockCLM a b c d * blockCLM e f g h =
      blockCLM (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) := by sorry
