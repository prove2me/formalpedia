-- Prove2me | Theorems.hex_b2.hex_32.Thm_BookProof_PermSector_essentiallySelfAdjointOn_fermionic
-- name    : BookProof.PermSector.essentiallySelfAdjointOn_fermionic
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-09T17:54:19.304988+00:00
-- url     : https://prove2.me/theorems/b2320716-53d5-4fc7-988b-c025afa04013
-- title:
--   `BookProof.PermSector.essentiallySelfAdjointOn_fermionic` (n : ℕ) (hesa : EssentiallySelfAdjointOn (sectorDom Hs D₂ n) (sectorOp Hs D₂ A n)) : EssentiallySelfAdjointOn (redDom (fer
-- statement:
--   Prove the following Lean 4 theorem from `ChapterPermutationSectorEsa`.
--
--   `BookProof.PermSector.essentiallySelfAdjointOn_fermionic` (n : ℕ) (hesa : EssentiallySelfAdjointOn (sectorDom Hs D₂ n) (sectorOp Hs D₂ A n)) : EssentiallySelfAdjointOn (redDom (fermionicProj Hs n) (sectorDom Hs D₂ n)) (redOp (sectorOp Hs D₂ A n) (isReducingProjection_fermionicProj Hs n) ((signRep Hs n).commutes_avgProj (hD := signRep_mem_sectorDom Hs D₂ n) (signRep_commutes_sectorDom Hs D₂ A n)))
--
--   Formalization note: Lean 4 identifier `BookProof.PermSector.essentiallySelfAdjointOn_fermionic`.

-- Generated from ChapterPermutationSectorEsa.lean — theorem BookProof.PermSector.essentiallySelfAdjointOn_fermionic
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_4a.hex_2a.Def_ChapterGraphCoreTransfer
import Definitions.hex_48.hex_d2.Def_ChapterReducingSubspaceEsa
import Definitions.hex_8c.hex_90.Def_ChapterGroupAverageEsa
import Definitions.hex_ba.hex_d1.Def_ChapterTensorPermutation
import Mathlib
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_99.hex_63.Def_ChapterGaugeUnconstrainedSpectrum
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
import Definitions.hex_99.hex_63.Def_ChapterGaugeUnconstrainedSpectrum
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Theorems.hex_34.hex_f7.Thm_BookProof_PermSector_isReducingProjection_fermionicProj
import Theorems.hex_52.hex_a8.Thm_BookProof_PermSector_permRep_mem_sectorDom
import Theorems.hex_e6.hex_61.Thm_BookProof_PermSector_permRep_commutes_sectorDom
import Theorems.hex_c7.hex_e0.Thm_BookProof_GroupAverage_UnitaryRep_commutes_avgProj
import Theorems.hex_ef.hex_23.Thm_BookProof_PermSector_signRep_mem_sectorDom
import Theorems.hex_7a.hex_73.Thm_BookProof_PermSector_signRep_commutes_sectorDom
open BookProof.ChapterGaugeUnconstrainedSpectrum
open BookProof.TensorCore
open BookProof.PermSector



open scoped TensorProduct
open BookProof.FarisLavine BookProof.GraphCore BookProof.ReducedEsa BookProof.TensorCore
open BookProof.TensorPerm

noncomputable section

variable (Hs : IPSpace) (D₂ : Submodule ℂ Hs.carrier) (A : D₂ →ₗ[ℂ] Hs.carrier)
  (D : Submodule ℂ Hs.carrier)

theorem BookProof.PermSector.essentiallySelfAdjointOn_fermionic (n : ℕ)
    (hesa : EssentiallySelfAdjointOn (sectorDom Hs D₂ n) (sectorOp Hs D₂ A n)) :
    EssentiallySelfAdjointOn
      (redDom (fermionicProj Hs n) (sectorDom Hs D₂ n))
      (redOp (sectorOp Hs D₂ A n) (isReducingProjection_fermionicProj Hs n)
        ((signRep Hs n).commutes_avgProj
          (hD := signRep_mem_sectorDom Hs D₂ n)
          (signRep_commutes_sectorDom Hs D₂ A n))) := by sorry
