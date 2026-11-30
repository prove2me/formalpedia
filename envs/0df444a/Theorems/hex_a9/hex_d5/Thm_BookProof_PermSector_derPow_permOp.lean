-- Prove2me | Theorems.hex_a9.hex_d5.Thm_BookProof_PermSector_derPow_permOp
-- name    : BookProof.PermSector.derPow_permOp
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T09:50:40.827972+00:00
-- url     : https://prove2.me/theorems/a9d55b48-de40-4ca0-9d74-8c618ee71701
-- title:
--   `BookProof.PermSector.derPow_permOp` (n : ℕ) (σ : Equiv.Perm (Fin n)) (t : ((domSpace Hs D₂).pow n).carrier) : derPow Hs D₂ A n (permOp (domSpace Hs D₂) n σ t) = permOp Hs n σ (der
-- statement:
--   Prove the following Lean 4 theorem from `ChapterPermutationSectorEsa`.
--
--   `BookProof.PermSector.derPow_permOp` (n : ℕ) (σ : Equiv.Perm (Fin n)) (t : ((domSpace Hs D₂).pow n).carrier) : derPow Hs D₂ A n (permOp (domSpace Hs D₂) n σ t) = permOp Hs n σ (derPow Hs D₂ A n t)
--
--   Formalization note: Lean 4 identifier `BookProof.PermSector.derPow_permOp`.

-- Generated from ChapterPermutationSectorEsa.lean — theorem BookProof.PermSector.derPow_permOp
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

theorem BookProof.PermSector.derPow_permOp (n : ℕ) (σ : Equiv.Perm (Fin n))
    (t : ((domSpace Hs D₂).pow n).carrier) :
    derPow Hs D₂ A n (permOp (domSpace Hs D₂) n σ t)
      = permOp Hs n σ (derPow Hs D₂ A n t) := by sorry
