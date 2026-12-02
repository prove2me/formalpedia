-- Prove2me | Theorems.hex_85.hex_7c.Thm_HansenPedersen_ConvexityCharacterization_star_mul_selfAdjoint_mul
-- name    : HansenPedersen.ConvexityCharacterization.star_mul_selfAdjoint_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:57:41.888209+00:00
-- url     : https://prove2.me/theorems/857ca230-f0d2-5fdf-946d-e2c4ce7d1169
-- title:
--   Convexity Characterization: star mul self Adjoint mul
-- statement:
--   Conjugating a self-adjoint operator by an arbitrary operator preserves
--   self-adjointness of the resulting `C* T C`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/CompressionInequality/BlockMatrix.lean#L50-L54
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/CompressionInequality/BlockMatrix.lean#L50-L54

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

theorem HansenPedersen.ConvexityCharacterization.star_mul_selfAdjoint_mul {T C : L K}
    (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (star C * T * C) := by sorry
