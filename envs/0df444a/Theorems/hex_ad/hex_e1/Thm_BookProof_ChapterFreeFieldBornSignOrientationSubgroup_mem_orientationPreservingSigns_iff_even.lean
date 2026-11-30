-- Prove2me | Theorems.hex_ad.hex_e1.Thm_BookProof_ChapterFreeFieldBornSignOrientationSubgroup_mem_orientationPreservingSigns_iff_even
-- name    : BookProof.ChapterFreeFieldBornSignOrientationSubgroup.mem_orientationPreservingSigns_iff_even
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-06T03:58:28.862792+00:00
-- url     : https://prove2.me/theorems/ade1dcd6-8221-4e3f-8cfb-8d312816f35f
-- title:
--   `BookProof.ChapterFreeFieldBornSignOrientationSubgroup.mem_orientationPreservingSigns_iff_even` (b : Fin n → Bool) : b ∈ orientationPreservingSigns n ↔ Even (flipCount b)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFreeFieldBornSignOrientationSubgroup`.
--
--   `BookProof.ChapterFreeFieldBornSignOrientationSubgroup.mem_orientationPreservingSigns_iff_even` (b : Fin n → Bool) : b ∈ orientationPreservingSigns n ↔ Even (flipCount b)
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterFreeFieldBornSignOrientationSubgroup.mem_orientationPreservingSigns_iff_even`.

-- Generated from ChapterFreeFieldBornSignOrientationSubgroup.lean — theorem BookProof.ChapterFreeFieldBornSignOrientationSubgroup.mem_orientationPreservingSigns_iff_even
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

theorem BookProof.ChapterFreeFieldBornSignOrientationSubgroup.mem_orientationPreservingSigns_iff_even (b : Fin n → Bool) :
    b ∈ orientationPreservingSigns n ↔ Even (flipCount b) := by sorry
