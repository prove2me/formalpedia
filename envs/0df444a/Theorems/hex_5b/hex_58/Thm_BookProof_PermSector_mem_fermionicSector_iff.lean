-- Prove2me | Theorems.hex_5b.hex_58.Thm_BookProof_PermSector_mem_fermionicSector_iff
-- name    : BookProof.PermSector.mem_fermionicSector_iff
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T09:51:26.42898+00:00
-- url     : https://prove2.me/theorems/5b5895bd-4cc8-4bf7-84dc-1fcc5f18af3e
-- title:
--   `BookProof.PermSector.mem_fermionicSector_iff` (n : ℕ) {x : (Hs.pow n).carrier} : x ∈ sector (fermionicProj Hs n) ↔ ∀ σ : Equiv.Perm (Fin n), permOp Hs n σ x = ((Equiv.Perm.sign σ
-- statement:
--   Prove the following Lean 4 theorem from `ChapterPermutationSectorEsa`.
--
--   `BookProof.PermSector.mem_fermionicSector_iff` (n : ℕ) {x : (Hs.pow n).carrier} : x ∈ sector (fermionicProj Hs n) ↔ ∀ σ : Equiv.Perm (Fin n), permOp Hs n σ x = ((Equiv.Perm.sign σ : ℤ) : ℂ) • x
--
--   Formalization note: Lean 4 identifier `BookProof.PermSector.mem_fermionicSector_iff`.

-- Generated from ChapterPermutationSectorEsa.lean — theorem BookProof.PermSector.mem_fermionicSector_iff
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_4a.hex_2a.Def_ChapterGraphCoreTransfer
import Definitions.hex_48.hex_d2.Def_ChapterReducingSubspaceEsa
import Definitions.hex_8c.hex_90.Def_ChapterGroupAverageEsa
import Definitions.hex_ba.hex_d1.Def_ChapterTensorPermutation
import Mathlib
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Definitions.hex_99.hex_63.Def_ChapterGaugeUnconstrainedSpectrum
import Definitions.hex_cd.hex_1e.Def_ChapterMaschkeFiniteGroup
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
import Definitions.hex_45.hex_38.Def_ChapterWignerLittleGroup
open BookProof.ChapterGaugeUnconstrainedSpectrum
open BookProof.ChapterMaschkeFiniteGroup
open BookProof.TensorCore
open BookProof.ChapterWignerLittleGroup
open BookProof.PermSector



open scoped TensorProduct
open BookProof.FarisLavine BookProof.GraphCore BookProof.ReducedEsa BookProof.TensorCore
open BookProof.GroupAverage BookProof.TensorPerm

noncomputable section

variable (Hs : IPSpace) (D₂ : Submodule ℂ Hs.carrier) (A : D₂ →ₗ[ℂ] Hs.carrier)
  (D : Submodule ℂ Hs.carrier)

theorem BookProof.PermSector.mem_fermionicSector_iff (n : ℕ) {x : (Hs.pow n).carrier} :
    x ∈ sector (fermionicProj Hs n)
      ↔ ∀ σ : Equiv.Perm (Fin n),
          permOp Hs n σ x = ((Equiv.Perm.sign σ : ℤ) : ℂ) • x := by sorry
