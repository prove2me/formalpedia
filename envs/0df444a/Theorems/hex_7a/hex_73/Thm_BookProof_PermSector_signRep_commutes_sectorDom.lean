-- Prove2me | Theorems.hex_7a.hex_73.Thm_BookProof_PermSector_signRep_commutes_sectorDom
-- name    : BookProof.PermSector.signRep_commutes_sectorDom
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-11T19:45:11.4854+00:00
-- url     : https://prove2.me/theorems/7a735037-b0cd-4320-bac4-f59e56d0ec9f
-- title:
--   `BookProof.PermSector.signRep_commutes_sectorDom` (n : ℕ) (σ : Equiv.Perm (Fin n)) (x : sectorDom Hs D₂ n) : sectorOp Hs D₂ A n ⟨(signRep Hs n).act σ (x : (Hs.pow n).carrier), sign
-- statement:
--   Prove the following Lean 4 theorem from `ChapterPermutationSectorEsa`.
--
--   `BookProof.PermSector.signRep_commutes_sectorDom` (n : ℕ) (σ : Equiv.Perm (Fin n)) (x : sectorDom Hs D₂ n) : sectorOp Hs D₂ A n ⟨(signRep Hs n).act σ (x : (Hs.pow n).carrier), signRep_mem_sectorDom Hs D₂ n σ _ x.2⟩ = (signRep Hs n).act σ (sectorOp Hs D₂ A n x)
--
--   Formalization note: Lean 4 identifier `BookProof.PermSector.signRep_commutes_sectorDom`.

-- Generated from ChapterPermutationSectorEsa.lean — theorem BookProof.PermSector.signRep_commutes_sectorDom
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_4a.hex_2a.Def_ChapterGraphCoreTransfer
import Definitions.hex_48.hex_d2.Def_ChapterReducingSubspaceEsa
import Definitions.hex_8c.hex_90.Def_ChapterGroupAverageEsa
import Definitions.hex_ba.hex_d1.Def_ChapterTensorPermutation
import Mathlib
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Definitions.hex_99.hex_63.Def_ChapterGaugeUnconstrainedSpectrum
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
import Definitions.hex_45.hex_38.Def_ChapterWignerLittleGroup
import Theorems.hex_ef.hex_23.Thm_BookProof_PermSector_signRep_mem_sectorDom
open BookProof.ChapterGaugeUnconstrainedSpectrum
open BookProof.TensorCore
open BookProof.ChapterWignerLittleGroup
open BookProof.PermSector



open scoped TensorProduct
open BookProof.FarisLavine BookProof.GraphCore BookProof.ReducedEsa BookProof.TensorCore
open BookProof.GroupAverage BookProof.TensorPerm

noncomputable section

variable (Hs : IPSpace) (D₂ : Submodule ℂ Hs.carrier) (A : D₂ →ₗ[ℂ] Hs.carrier)
  (D : Submodule ℂ Hs.carrier)

theorem BookProof.PermSector.signRep_commutes_sectorDom (n : ℕ) (σ : Equiv.Perm (Fin n))
    (x : sectorDom Hs D₂ n) :
    sectorOp Hs D₂ A n ⟨(signRep Hs n).act σ (x : (Hs.pow n).carrier),
        signRep_mem_sectorDom Hs D₂ n σ _ x.2⟩
      = (signRep Hs n).act σ (sectorOp Hs D₂ A n x) := by sorry
