-- Prove2me | Theorems.hex_72.hex_bf.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_zero_zero
-- name    : HansenPedersen.ConvexityCharacterization.blockCLM_zero_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:57:42.386224+00:00
-- url     : https://prove2.me/theorems/72bf3b1e-f010-5954-bd69-523773ee7fb3
-- title:
--   Convexity Characterization: block CLM zero zero
-- statement:
--   A block operator with zero off-diagonal entries is the internal diagonal
--   map.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/CompressionInequality/BlockMatrix.lean#L76-L79
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/CompressionInequality/BlockMatrix.lean#L76-L79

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

theorem HansenPedersen.ConvexityCharacterization.blockCLM_zero_zero (a d : L K) :
    blockCLM a 0 0 d = HansenPedersen.Internal.diagMapCLM a d := by sorry
