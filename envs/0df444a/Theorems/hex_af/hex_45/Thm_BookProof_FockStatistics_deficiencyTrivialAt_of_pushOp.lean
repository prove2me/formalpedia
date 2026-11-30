-- Prove2me | Theorems.hex_af.hex_45.Thm_BookProof_FockStatistics_deficiencyTrivialAt_of_pushOp
-- name    : BookProof.FockStatistics.deficiencyTrivialAt_of_pushOp
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-08T20:29:51.443938+00:00
-- url     : https://prove2.me/theorems/af457aec-26b7-4b9d-b9b0-1db0ec21b91d
-- title:
--   `BookProof.FockStatistics.deficiencyTrivialAt_of_pushOp` (U : F →ₗᵢ[ℂ] G) {D : Submodule ℂ F} (T : D →ₗ[ℂ] F) {z : ℂ} (h : DeficiencyTrivialAt (pushDom U D) (pushOp U T) z) : Defic
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFockStatisticsEsa`.
--
--   `BookProof.FockStatistics.deficiencyTrivialAt_of_pushOp` (U : F →ₗᵢ[ℂ] G) {D : Submodule ℂ F} (T : D →ₗ[ℂ] F) {z : ℂ} (h : DeficiencyTrivialAt (pushDom U D) (pushOp U T) z) : DeficiencyTrivialAt D T z
--
--   Formalization note: Lean 4 identifier `BookProof.FockStatistics.deficiencyTrivialAt_of_pushOp`.

-- Generated from ChapterFockStatisticsEsa.lean — theorem BookProof.FockStatistics.deficiencyTrivialAt_of_pushOp
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_48.hex_d2.Def_ChapterReducingSubspaceEsa
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
import Definitions.hex_8c.hex_90.Def_ChapterGroupAverageEsa
import Definitions.hex_ba.hex_d1.Def_ChapterTensorPermutation
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Definitions.hex_2f.hex_54.Def_ChapterSecondQuantizationCoreEsa
import Definitions.hex_c4.hex_0f.Def_ChapterEsaOneParticleDGamma
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Mathlib
import Definitions.hex_d9.hex_28.Def_ChapterFockStatisticsEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_4a.hex_2a.Def_ChapterGraphCoreTransfer
import Definitions.hex_78.hex_31.Def_ChapterFockStatisticsCompletion
import Definitions.hex_8c.hex_90.Def_ChapterGroupAverageEsa
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Definitions.hex_45.hex_72.Def_ChapterScalarDGammaEsa
open BookProof.GraphCore



open scoped TensorProduct ENNReal
open BookProof.FarisLavine BookProof.GraphCore BookProof.ReducedEsa BookProof.TensorCore
open BookProof.TensorPerm BookProof.PermSector
open BookProof.SecondQuantizationCore BookProof.DirectSumEsa

noncomputable section

variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

theorem BookProof.FockStatistics.deficiencyTrivialAt_of_pushOp (U : F →ₗᵢ[ℂ] G) {D : Submodule ℂ F} (T : D →ₗ[ℂ] F)
    {z : ℂ} (h : DeficiencyTrivialAt (pushDom U D) (pushOp U T) z) :
    DeficiencyTrivialAt D T z := by sorry
