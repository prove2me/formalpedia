-- Prove2me | Theorems.hex_b3.hex_79.Thm_BookProof_ChapterFreeFieldBornSignOrientationSubgroup_sub_mem_orientationPreservingSigns_iff
-- name    : BookProof.ChapterFreeFieldBornSignOrientationSubgroup.sub_mem_orientationPreservingSigns_iff
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-06T03:59:04.416647+00:00
-- url     : https://prove2.me/theorems/b3791712-1e27-4cf7-affe-0927a29b41e8
-- title:
--   `BookProof.ChapterFreeFieldBornSignOrientationSubgroup.sub_mem_orientationPreservingSigns_iff` (b₁ b₂ : Fin n → Bool) : b₁ - b₂ ∈ orientationPreservingSigns n ↔ (b₁ ∈ orientationPr
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFreeFieldBornSignOrientationSubgroup`.
--
--   `BookProof.ChapterFreeFieldBornSignOrientationSubgroup.sub_mem_orientationPreservingSigns_iff` (b₁ b₂ : Fin n → Bool) : b₁ - b₂ ∈ orientationPreservingSigns n ↔ (b₁ ∈ orientationPreservingSigns n ↔ b₂ ∈ orientationPreservingSigns n)
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterFreeFieldBornSignOrientationSubgroup.sub_mem_orientationPreservingSigns_iff`.

-- Generated from ChapterFreeFieldBornSignOrientationSubgroup.lean — theorem BookProof.ChapterFreeFieldBornSignOrientationSubgroup.sub_mem_orientationPreservingSigns_iff
import Definitions.hex_d2.hex_39.Def_ChapterFreeFieldBornSignHom
import Definitions.hex_5b.hex_b3.Def_ChapterFreeFieldBornSignMatrix
import Definitions.hex_19.hex_3d.Def_ChapterFreeFieldBornSignOrientation
import Definitions.hex_14.hex_4f.Def_ChapterFreeFieldBornSignOrientationKernel
import Definitions.hex_e5.hex_ee.Def_ChapterFreeFieldBornSignOrientationCard
import Mathlib
import Definitions.hex_24.hex_45.Def_ChapterFreeFieldBornSignOrientationSubgroup
open BookProof.ChapterFreeFieldBornSignOrientationSubgroup

variable {n : ℕ}


open BookProof.ChapterFreeFieldBornSignHom
open BookProof.ChapterFreeFieldBornSignMatrix
open BookProof.ChapterFreeFieldBornSignOrientation
open BookProof.ChapterFreeFieldBornSignOrientationKernel
open BookProof.ChapterFreeFieldBornSignOrientationCard

theorem BookProof.ChapterFreeFieldBornSignOrientationSubgroup.sub_mem_orientationPreservingSigns_iff (b₁ b₂ : Fin n → Bool) :
    b₁ - b₂ ∈ orientationPreservingSigns n ↔
      (b₁ ∈ orientationPreservingSigns n ↔
       b₂ ∈ orientationPreservingSigns n) := by sorry
