-- Prove2me | Theorems.hex_62.hex_3c.Thm_HansenPedersen_ConvexityCharacterization_signFlip_block_mem_unitary
-- name    : HansenPedersen.ConvexityCharacterization.signFlip_block_mem_unitary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:59:24.534194+00:00
-- url     : https://prove2.me/theorems/623c769b-523f-505b-81a7-44048396c59b
-- title:
--   Convexity Characterization: sign Flip block mem unitary
-- statement:
--   The diagonal block `diag(1, -1)` is unitary on the doubled Hilbert space;
--   it is used as a sign-changing auxiliary block.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/CompressionInequality/JuliaUnitary.lean#L136-L153
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/CompressionInequality/JuliaUnitary.lean#L136-L153

import Definitions.hex_42.hex_c1.Def_Quantum_TraceInequality_Core
import Definitions.hex_2a.hex_2b.Def_Quantum_TraceInequality_CompressionInequality_BlockMatrix
import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_be.hex_4e.Def_Quantum_TraceInequality_CompressionInequality_DefectOperators
import Definitions.hex_8e.hex_79.Def_Quantum_TraceInequality_CompressionInequality_JuliaUnitary
set_option autoImplicit true
open HansenPedersen
universe u v
open CFC MeasureTheory
open scoped Topology
open Filter
open HansenPedersen.ConvexityCharacterization
open scoped ComplexOrder

theorem HansenPedersen.ConvexityCharacterization.signFlip_block_mem_unitary {K : Type u}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [ContinuousFunctionalCalculus ℝ (L K) IsSelfAdjoint] [Nontrivial (L K)] :
    blockCLM (1 : L K) 0 0 (- (1 : L K)) ∈ unitary (L (WithLp 2 (K × K))) := by sorry
