-- Prove2me | Theorems.hex_4b.hex_57.Thm_HansenPedersen_ConvexityCharacterization_julia_block_mem_unitary
-- name    : HansenPedersen.ConvexityCharacterization.julia_block_mem_unitary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:59:24.087595+00:00
-- url     : https://prove2.me/theorems/4b572a01-056a-5227-a7b5-25a462216e76
-- title:
--   Convexity Characterization: julia block mem unitary
-- statement:
--   The Julia block matrix of a contraction `C`, formed from the left and right
--   defect operators, is unitary on the doubled Hilbert space.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/CompressionInequality/JuliaUnitary.lean#L49-L132
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/CompressionInequality/JuliaUnitary.lean#L49-L132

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

theorem HansenPedersen.ConvexityCharacterization.julia_block_mem_unitary {K : Type u}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [ContinuousFunctionalCalculus ℝ (L K) IsSelfAdjoint] [Nontrivial (L K)]
    {C : L K} (hC : ‖C‖ ≤ 1) :
    blockCLM C (-(defectLeft C)) (defectRight C) (star C) ∈
      unitary (L (WithLp 2 (K × K))) := by sorry
