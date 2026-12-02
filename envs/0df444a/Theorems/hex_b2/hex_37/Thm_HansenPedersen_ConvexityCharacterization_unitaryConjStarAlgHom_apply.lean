-- Prove2me | Theorems.hex_b2.hex_37.Thm_HansenPedersen_ConvexityCharacterization_unitaryConjStarAlgHom_apply
-- name    : HansenPedersen.ConvexityCharacterization.unitaryConjStarAlgHom_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:58:28.540158+00:00
-- url     : https://prove2.me/theorems/b237738d-e2be-56c2-a523-63374a5226ac
-- title:
--   Convexity Characterization: unitary Conj Star Alg Hom apply
-- statement:
--   Evaluates `unitaryConjStarAlgHom` as the concrete conjugation
--   `A ↦ U* A U`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/CompressionInequality/RotatedBlockCompression.lean#L53-L55
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/CompressionInequality/RotatedBlockCompression.lean#L53-L55

import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_67.hex_4b.Def_Quantum_TraceInequality_CompressionInequality_SpectralBounds
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Definitions.hex_b3.hex_b9.Def_Quantum_TraceInequality_CompressionInequality_RotatedBlockCompression
set_option autoImplicit true
open HansenPedersen
universe u
open CFC MeasureTheory
open scoped Topology
open Filter
open HansenPedersen.ConvexityCharacterization
variable {K : Type*}
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable [ContinuousFunctionalCalculus ℝ (L K) IsSelfAdjoint] [Nontrivial (L K)]
omit [ContinuousFunctionalCalculus ℝ (L K) IsSelfAdjoint] [Nontrivial (L K)]

theorem HansenPedersen.ConvexityCharacterization.unitaryConjStarAlgHom_apply (U : unitary (L K)) (A : L K) :
    unitaryConjStarAlgHom U A = star (↑U : L K) * A * (↑U : L K) := by sorry
