-- Prove2me | Theorems.hex_ac.hex_10.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_apply
-- name    : HansenPedersen.ConvexityCharacterization.blockCLM_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:57:42.333166+00:00
-- url     : https://prove2.me/theorems/ac1017ca-657d-5a60-97fd-797efbdac2e7
-- title:
--   Convexity Characterization: block CLM apply
-- statement:
--   Evaluation formula for `blockCLM` on the two components of `WithLp 2`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/CompressionInequality/BlockMatrix.lean#L68-L71
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/CompressionInequality/BlockMatrix.lean#L68-L71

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

theorem HansenPedersen.ConvexityCharacterization.blockCLM_apply (a b c d : L K) (x : WithLp 2 (K × K)) :
    blockCLM a b c d x =
      WithLp.toLp 2 (a x.fst + b x.snd, c x.fst + d x.snd) := by sorry
