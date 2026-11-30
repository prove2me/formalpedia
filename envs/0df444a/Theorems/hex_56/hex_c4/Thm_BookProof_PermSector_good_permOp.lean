-- Prove2me | Theorems.hex_56.hex_c4.Thm_BookProof_PermSector_good_permOp
-- name    : BookProof.PermSector.good_permOp
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-11T17:07:16.913979+00:00
-- url     : https://prove2.me/theorems/56c4695e-c253-47f3-9052-69193806b18c
-- title:
--   `BookProof.PermSector.good_permOp` : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), Good Hs D₂ A D n (permOp (domSpace Hs D₂) n σ) (permOp Hs n σ)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterPermutationSectorEsa`.
--
--   `BookProof.PermSector.good_permOp` : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), Good Hs D₂ A D n (permOp (domSpace Hs D₂) n σ) (permOp Hs n σ)
--
--   Formalization note: Lean 4 identifier `BookProof.PermSector.good_permOp`.

-- Generated from ChapterPermutationSectorEsa.lean — theorem BookProof.PermSector.good_permOp
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_4a.hex_2a.Def_ChapterGraphCoreTransfer
import Definitions.hex_48.hex_d2.Def_ChapterReducingSubspaceEsa
import Definitions.hex_8c.hex_90.Def_ChapterGroupAverageEsa
import Definitions.hex_ba.hex_d1.Def_ChapterTensorPermutation
import Mathlib
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Definitions.hex_99.hex_63.Def_ChapterGaugeUnconstrainedSpectrum
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
open BookProof.ChapterGaugeUnconstrainedSpectrum
open BookProof.TensorCore
open BookProof.PermSector



open scoped TensorProduct
open BookProof.FarisLavine BookProof.GraphCore BookProof.ReducedEsa BookProof.TensorCore
open BookProof.GroupAverage BookProof.TensorPerm

noncomputable section

variable (Hs : IPSpace) (D₂ : Submodule ℂ Hs.carrier) (A : D₂ →ₗ[ℂ] Hs.carrier)
  (D : Submodule ℂ Hs.carrier)

theorem BookProof.PermSector.good_permOp : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
    Good Hs D₂ A D n (permOp (domSpace Hs D₂) n σ) (permOp Hs n σ) := by sorry
