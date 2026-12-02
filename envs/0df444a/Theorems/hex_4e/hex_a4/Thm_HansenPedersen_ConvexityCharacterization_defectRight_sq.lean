-- Prove2me | Theorems.hex_4e.hex_a4.Thm_HansenPedersen_ConvexityCharacterization_defectRight_sq
-- name    : HansenPedersen.ConvexityCharacterization.defectRight_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:58:44.288054+00:00
-- url     : https://prove2.me/theorems/4ea40794-ce85-5a37-858a-5a1c981af2d7
-- title:
--   Convexity Characterization: defect Right sq
-- statement:
--   For a contraction `C`, the square of the right defect operator is
--   `1 - C* C`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/CompressionInequality/DefectOperators.lean#L130-L156
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/CompressionInequality/DefectOperators.lean#L130-L156

import Definitions.hex_13.hex_9d.Def_Quantum_TraceInequality_UnitaryBlockMatrix
import Definitions.hex_42.hex_c1.Def_Quantum_TraceInequality_Core
import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_2a.hex_2b.Def_Quantum_TraceInequality_CompressionInequality_BlockMatrix
import Definitions.hex_be.hex_4e.Def_Quantum_TraceInequality_CompressionInequality_DefectOperators
set_option autoImplicit true
open HansenPedersen
universe u v
open CFC MeasureTheory
open scoped Topology
open Filter
open HansenPedersen.ConvexityCharacterization
open scoped ComplexOrder

theorem HansenPedersen.ConvexityCharacterization.defectRight_sq {K : Type u}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [ContinuousFunctionalCalculus ℝ (L K) IsSelfAdjoint] [Nontrivial (L K)]
    {C : L K} (hC : ‖C‖ ≤ 1) :
    defectRight C * defectRight C = (1 : L K) - star C * C := by sorry
