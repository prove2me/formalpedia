-- Prove2me | Theorems.hex_ad.hex_79.Thm_BookProof_ChapterFreeFieldBornSignOrientationKernel_orientationPreserving_xor_iff
-- name    : BookProof.ChapterFreeFieldBornSignOrientationKernel.orientationPreserving_xor_iff
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-05T20:07:14.433499+00:00
-- url     : https://prove2.me/theorems/ad79d48a-2cec-4e9b-af75-076fcb4717f6
-- title:
--   `BookProof.ChapterFreeFieldBornSignOrientationKernel.orientationPreserving_xor_iff` (b₁ b₂ : Fin n → Bool) : flipMatrix (fun k => xor (b₁ k) (b₂ k)) ∈ Matrix.specialOrthogonalGroup
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFreeFieldBornSignOrientationKernel`.
--
--   `BookProof.ChapterFreeFieldBornSignOrientationKernel.orientationPreserving_xor_iff` (b₁ b₂ : Fin n → Bool) : flipMatrix (fun k => xor (b₁ k) (b₂ k)) ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ↔ (flipMatrix b₁ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ↔ flipMatrix b₂ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterFreeFieldBornSignOrientationKernel.orientationPreserving_xor_iff`.

-- Generated from ChapterFreeFieldBornSignOrientationKernel.lean — theorem BookProof.ChapterFreeFieldBornSignOrientationKernel.orientationPreserving_xor_iff
import Definitions.hex_d2.hex_39.Def_ChapterFreeFieldBornSignHom
import Definitions.hex_5b.hex_b3.Def_ChapterFreeFieldBornSignMatrix
import Definitions.hex_19.hex_3d.Def_ChapterFreeFieldBornSignOrientation
import Mathlib
import Definitions.hex_14.hex_4f.Def_ChapterFreeFieldBornSignOrientationKernel
open BookProof.ChapterFreeFieldBornSignOrientationKernel

variable {n : ℕ}


open BookProof.ChapterFreeFieldBornSignHom
open BookProof.ChapterFreeFieldBornSignMatrix
open BookProof.ChapterFreeFieldBornSignOrientation

theorem BookProof.ChapterFreeFieldBornSignOrientationKernel.orientationPreserving_xor_iff (b₁ b₂ : Fin n → Bool) :
    flipMatrix (fun k => xor (b₁ k) (b₂ k)) ∈
        Matrix.specialOrthogonalGroup (Fin n) ℝ ↔
      (flipMatrix b₁ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ↔
       flipMatrix b₂ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) := by sorry
