-- Prove2me | Theorems.hex_d6.hex_0a.Thm_BookProof_FockStatistics_mem_cbosonicSector_iff_inc
-- name    : BookProof.FockStatistics.mem_cbosonicSector_iff_inc
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-10T07:01:41.769484+00:00
-- url     : https://prove2.me/theorems/d60a9537-3794-4077-8fee-033518288d8c
-- title:
--   `BookProof.FockStatistics.mem_cbosonicSector_iff_inc` (n : ℕ) {x : fockSector Hs n} : x ∈ sector (cbosonicProj Hs n) ↔ ∀ σ : Equiv.Perm (Fin n), (cpermRep Hs n).act σ x = x
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFockStatisticsCompletion`.
--
--   `BookProof.FockStatistics.mem_cbosonicSector_iff_inc` (n : ℕ) {x : fockSector Hs n} : x ∈ sector (cbosonicProj Hs n) ↔ ∀ σ : Equiv.Perm (Fin n), (cpermRep Hs n).act σ x = x
--
--   Formalization note: Lean 4 identifier `BookProof.FockStatistics.mem_cbosonicSector_iff_inc`.
--
--   Replaces the unuploadable node `BookProof_FockStatistics_mem_cbosonicSector_iff`, whose statement name is already declared inside its published definition bundle; the `_inc` suffix publishes the same statement as its own node.

-- Generated from ChapterFockStatisticsCompletion.lean — theorem BookProof.FockStatistics.mem_cbosonicSector_iff_inc
import Definitions.hex_48.hex_d2.Def_ChapterReducingSubspaceEsa
import Mathlib
import Definitions.hex_78.hex_31.Def_ChapterFockStatisticsCompletion
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
import Definitions.hex_45.hex_38.Def_ChapterWignerLittleGroup
import Definitions.hex_8c.hex_90.Def_ChapterGroupAverageEsa
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Definitions.hex_35.hex_54.Def_ChapterWignerOrbitClassification
import Definitions.hex_2f.hex_54.Def_ChapterSecondQuantizationCoreEsa
open BookProof.TensorCore
open BookProof.ChapterWignerLittleGroup



open BookProof.ReducedEsa
open BookProof.SecondQuantizationCore

noncomputable section

variable {G : Type*} [Group G] [Fintype G] {F : Type*} [NormedAddCommGroup F]
  [InnerProductSpace ℂ F]
variable (Hs : IPSpace) (D : Submodule ℂ Hs.carrier) (A : D →ₗ[ℂ] Hs.carrier)

theorem BookProof.FockStatistics.mem_cbosonicSector_iff_inc (n : ℕ) {x : fockSector Hs n} :
    x ∈ sector (cbosonicProj Hs n) ↔ ∀ σ : Equiv.Perm (Fin n), (cpermRep Hs n).act σ x = x := by sorry
