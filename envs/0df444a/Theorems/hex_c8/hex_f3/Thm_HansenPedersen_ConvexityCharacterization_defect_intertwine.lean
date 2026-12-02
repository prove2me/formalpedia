-- Prove2me | Theorems.hex_c8.hex_f3.Thm_HansenPedersen_ConvexityCharacterization_defect_intertwine
-- name    : HansenPedersen.ConvexityCharacterization.defect_intertwine
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:58:44.715523+00:00
-- url     : https://prove2.me/theorems/c8f34e1d-9245-5579-b149-b87e6d4cad0f
-- title:
--   Convexity Characterization: defect intertwine
-- statement:
--   The contraction intertwines its right and left defect operators:
--   `C D_C = D_{C*} C`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/CompressionInequality/DefectOperators.lean#L190-L203
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/CompressionInequality/DefectOperators.lean#L190-L203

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

theorem HansenPedersen.ConvexityCharacterization.defect_intertwine {K : Type u}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [ContinuousFunctionalCalculus ℝ (L K) IsSelfAdjoint] [Nontrivial (L K)]
    {C : L K} (hC : ‖C‖ ≤ 1) :
    C * defectRight C = defectLeft C * C := by sorry
