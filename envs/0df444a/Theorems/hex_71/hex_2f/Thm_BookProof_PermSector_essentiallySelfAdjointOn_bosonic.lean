-- Prove2me | Theorems.hex_71.hex_2f.Thm_BookProof_PermSector_essentiallySelfAdjointOn_bosonic
-- name    : BookProof.PermSector.essentiallySelfAdjointOn_bosonic
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-09T17:23:41.696588+00:00
-- url     : https://prove2.me/theorems/712f8eae-ceef-4588-92be-119973b40c7c
-- title:
--   `BookProof.PermSector.essentiallySelfAdjointOn_bosonic` (n : ℕ) (hesa : EssentiallySelfAdjointOn (sectorDom Hs D₂ n) (sectorOp Hs D₂ A n)) : EssentiallySelfAdjointOn (redDom (boson
-- statement:
--   Prove the following Lean 4 theorem from `ChapterPermutationSectorEsa`.
--
--   `BookProof.PermSector.essentiallySelfAdjointOn_bosonic` (n : ℕ) (hesa : EssentiallySelfAdjointOn (sectorDom Hs D₂ n) (sectorOp Hs D₂ A n)) : EssentiallySelfAdjointOn (redDom (bosonicProj Hs n) (sectorDom Hs D₂ n)) (redOp (sectorOp Hs D₂ A n) (isReducingProjection_bosonicProj Hs n) ((permRep Hs n).commutes_avgProj (hD := permRep_mem_sectorDom Hs D₂ n) (permRep_commutes_sectorDom Hs D₂ A n)))
--
--   Formalization note: Lean 4 identifier `BookProof.PermSector.essentiallySelfAdjointOn_bosonic`.

-- Generated from ChapterPermutationSectorEsa.lean — theorem BookProof.PermSector.essentiallySelfAdjointOn_bosonic
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_4a.hex_2a.Def_ChapterGraphCoreTransfer
import Definitions.hex_48.hex_d2.Def_ChapterReducingSubspaceEsa
import Definitions.hex_8c.hex_90.Def_ChapterGroupAverageEsa
import Definitions.hex_ba.hex_d1.Def_ChapterTensorPermutation
import Mathlib
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Theorems.hex_5e.hex_40.Thm_BookProof_PermSector_isReducingProjection_bosonicProj
import Theorems.hex_52.hex_a8.Thm_BookProof_PermSector_permRep_mem_sectorDom
import Theorems.hex_e6.hex_61.Thm_BookProof_PermSector_permRep_commutes_sectorDom
import Theorems.hex_c7.hex_e0.Thm_BookProof_GroupAverage_UnitaryRep_commutes_avgProj
open BookProof.TensorCore
open BookProof.PermSector



open scoped TensorProduct
open BookProof.FarisLavine BookProof.GraphCore BookProof.ReducedEsa BookProof.TensorCore
open BookProof.TensorPerm

noncomputable section

variable (Hs : IPSpace) (D₂ : Submodule ℂ Hs.carrier) (A : D₂ →ₗ[ℂ] Hs.carrier)
  (D : Submodule ℂ Hs.carrier)

theorem BookProof.PermSector.essentiallySelfAdjointOn_bosonic (n : ℕ)
    (hesa : EssentiallySelfAdjointOn (sectorDom Hs D₂ n) (sectorOp Hs D₂ A n)) :
    EssentiallySelfAdjointOn
      (redDom (bosonicProj Hs n) (sectorDom Hs D₂ n))
      (redOp (sectorOp Hs D₂ A n) (isReducingProjection_bosonicProj Hs n)
        ((permRep Hs n).commutes_avgProj
          (hD := permRep_mem_sectorDom Hs D₂ n)
          (permRep_commutes_sectorDom Hs D₂ A n))) := by sorry
