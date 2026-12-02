-- Prove2me | Theorems.hex_64.hex_57.Thm_HansenPedersen_ConvexityCharacterization_defectLeft_selfAdjoint
-- name    : HansenPedersen.ConvexityCharacterization.defectLeft_selfAdjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:58:44.34993+00:00
-- url     : https://prove2.me/theorems/645767ac-d7ab-5d89-8cd4-23f6401af93c
-- title:
--   Convexity Characterization: defect Left self Adjoint
-- statement:
--   The left defect operator is self-adjoint.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/CompressionInequality/DefectOperators.lean#L121-L126
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/CompressionInequality/DefectOperators.lean#L121-L126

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

theorem HansenPedersen.ConvexityCharacterization.defectLeft_selfAdjoint {K : Type u}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [ContinuousFunctionalCalculus ℝ (L K) IsSelfAdjoint] [Nontrivial (L K)]
    (C : L K) :
    IsSelfAdjoint (defectLeft C) := by sorry
